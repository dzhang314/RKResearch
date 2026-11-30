"""Actual ninth projected high-read obstruction on the frozen constant branch."""
import runpy
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from types import SimpleNamespace
from sympy import Matrix, factor, rem, symbols

here=Path(__file__).resolve().parent
with redirect_stdout(StringIO()):
    q=SimpleNamespace(**runpy.run_path(str(
        here.parent / "dirk14-null-restore-constant-eight" / "replay.py")))

# Exact three-receiver interpolation and common high correcting numerator.
x,u,v,c=symbols("x u v c")
d,f,g=symbols("d f g")
K=x**3-d*x*x+f*x-g
# Use exact integer-scaled R throughout these coefficient checks.
R=3*x*x-3*d*x+3*f+1
coef=lambda p:rem(p,K,x).expand().coeff(x,2)
assert coef(x*R)==0 and coef((1-3*x*x)*R)==0
assert coef(x**3*R)==d+3*g
f0=Matrix([[t for t in (u,v,c)],[t**3 for t in (u,v,c)],[1-3*t*t for t in (u,v,c)]])
assert factor(f0.det()+(u-v)*(u-c)*(v-c)*(u+v+c+3*u*v*c))==0

# Tighten only the dependent brackets, without choosing a different root.
H=q.head
e=q.etmid+q.A(0,q.b("1e-23").upper())
assert q.eta.lower()<e.lower() and e.upper()<q.eta.upper()
assert q.sign(q.qq(e.lower()))*q.sign(q.qq(e.upper()))==-1
q.nz(q.qq.derivative()(e))
L,alpha,site,E=q.scale(H,e,q.A0)
fill=[]
for j,tube in enumerate(q.tubes):
    t=q.root(q.Lm,*tube,digits=60)+q.A(0,q.b("1e-16").upper())
    assert q.fill[j].lower()<t.lower() and t.upper()<q.fill[j].upper()
    assert q.sign(L(t.lower()))*q.sign(L(t.upper()))==-1
    q.nz(L.derivative()(t))
    fill.append(t)
D,V0,E0,h,y=q.relevant(H,e,L,alpha,E,fill[2])
assert 0 in D
diag=V0/q.nz(E0)
target=H.target(y,q.Z,h)
self=[y**j for j in range(6)]+[q.Z,h,y*h]
tap=q.solve(H.feat[:7],[w-diag*v for w,v in zip(target[:7],self[:7])])+[diag]
Y,G,T,rows=[*H.Y,y],[*H.G,q.Z],[*H.H,h],[*H.rows,tap]
ix=[3,2,4,5,6,7]
early=[3*e*Y[i]-2 for i in ix]
tail=[fill[i] for i in (0,1,3)]
late=[3*x-2 for x in tail]
B=q.hull(early)
H9=q.hull(early+late)
dH=H9.derivative()
test=lambda t:[t,t**3,1-3*t*t]
M=[[test(t)[j]/q.nz(dH(t)) for t in late] for j in range(3)]
q.nz(q.Mat(M).det())
L3=q.hull(late)
den=q.nz(3*late[0]*late[1]*late[2]+sum(late,q.Z))
# The sign-transparent actual R2: -(3x²-3s1 x+3s2+1)/(s1+3s3).
corr=-(3*q.X**2+3*L3[2]*q.X+3*L3[1]+1)*(1/den)
wants=[]
for j,C in enumerate([q.powers(Y,6),[t*t*v for t,v in zip(Y,T)],[t**3*v for t,v in zip(Y,T)]]):
    ratio=[]
    for i in ix:
        val=q.dot(rows[i],C)
        if j==0:
            val-=Y[i]**7/7+q.b(q.Q(15,7))*G[i]
        ratio.append(val/q.nz(T[i]))
    S=q.fit(early,ratio)
    form=S+B*corr*S[5]
    exact=q.solve(M,[-sum(test(t)[k]*v/q.nz(dH(t)) for t,v in zip(early,ratio))
                    for k in range(3)])
    assert all(0 in r-form(t) for r,t in zip(exact,late))
    wants.append(exact)
print("projected receiver pivot live; exact common correction verifies all three high outputs")

for k,t in enumerate(tail):
    y=t/q.nz(e)
    v=q.nz(t*e**3*alpha/q.nz(q.moment(q.W*E*q.quotient_num(L,t))))
    yf,gf,hf=[*Y,y],[*G,q.Z],[*T,v]
    feat=[q.powers(yf,j) for j in range(6)]+[gf,hf,[a*b for a,b in zip(yf,hf)]]
    target=H.target(y,q.Z,v)
    row=q.solve(feat,target)
    assert all(0 in q.dot(row,c)-b for c,b in zip(feat,target))
    outs=[q.powers(yf,6),[a*a*b for a,b in zip(yf,hf)],[a**3*b for a,b in zip(yf,hf)]]
    diff=[q.dot(row,c)-v*wants[j][k]-(y**7/7 if j==0 else q.Z) for j,c in enumerate(outs)]
    print("possible ninth label",t.str(10),"nine exact low reads; three high failures:",
          *(q.nz(w).str(10) for w in diff))
