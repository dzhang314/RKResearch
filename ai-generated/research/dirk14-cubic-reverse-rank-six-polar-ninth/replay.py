from contextlib import redirect_stdout
from io import StringIO
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from math import prod
from functools import lru_cache
import sympy as S

p=Path(__file__).resolve().parents[1]/"dirk14-order-six-cubic-reverse-rank-four-old"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="621f2c4e967e25ec79597da2558dad2509e9f79aae459fc89003deab93b6ec4b"
buf=StringIO()
with redirect_stdout(buf):m=run_path(str(p))
assert buf.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,nz,check,Q,form,solve,dot,tr,tree,hull,integ=[m[k]for k in
    ("bb","Z","O","nz","check","Q","form","solve","dot","tr","tree","hull","integ")]
C,h,U,mu=m["D"],m["hc"],m["U"],m["mu"]
F6=m["V"]
F7=F6[:3]+[[x*y for x,y in zip(C,F6[2],strict=True)],F6[3],[x*y for x,y in zip(C,F6[3],strict=True)]]
R=[L[1:7]for L in F7]
unP=lambda t:16-120*t+240*t*t-140*t**3
Qp=list(map(bb,(0,16,-136,360,-380,140)))
Up=list(map(bb,(0,0,8,-40,60,-28)))
ev=lambda P,t:sum((p*t**j for j,p in enumerate(P)),start=Z)
e,self9=bb(Q(14,15)),bb(Q(-1,15))
he=mu*unP(e);Ue=U(e)
def weightH(mh,md):
    return [Z]+solve(R,[mh,e*mh,e*e*mh,e**3*mh,md,e*md])+[Z]

delta=Z

X=S.Symbol("X")
P=16-120*X+240*X*X-140*X**3
Q0=X*(1-X)*P
U0=4*X*X*(1-X)*(7*X*X-8*X+2)
J=lambda f:S.Poly(f,X).integrate().as_expr()
N=-P*X*X*(1-X)/12
assert S.expand(J(Q0)-N-U0*(Q(7,6)-5*X/4))==0
assert S.expand(J(U0)-N-U0*(Q(1,6)-X/4))==0
assert (Q(7,6)-5*Q(14,15)/4)==0 and Q(1,6)-Q(14,15)/4==Q(-1,15)

assert abs(Ue).lower()>bb(".13")
theta=weightH(he,delta)
Jq=integ(Qp,e);Ju=integ(Up,e)
check(dot(theta,[x*(1-x)*unP(x)for x in C])-ev(Qp,e))
check(dot(theta,[U(x)for x in C])-delta)
check(Jq-dot(theta,[integ(Qp,x)for x in C]))
check(Ju-dot(theta,[integ(Up,x)for x in C])-self9*(Ue-delta))
check(he*he-dot(theta,[p*p for p in h]))
A8=m["A8"]
reg=lambda v:[dot(L,v)for L in A8]
P5=[[x**j for x in C]for j in range(6)]
P9=[e**j for j in range(6)]
CY6=[he,e*he,e*e*he,delta]
T1=[e**(j+1)/(j+1)+dot(theta,[y-x**(j+1)/(j+1)for y,x in zip(reg(P5[j]),C,strict=True)])for j in range(6)]
T2=[dot(theta,reg(V))for V in F6]
a9=solve(P5+F6[:2],[v-self9*y for v,y in zip(T1+T2[:2],P9+CY6[:2],strict=True)])
for A,z,b in zip(P5+F6,P9+CY6,T1+T2,strict=True):check(dot(a9,A)+self9*z-b)
assert abs(a9[5]).lower()>bb(".001")
A9=A8+[a9+[self9]]
C9=C+[e]
assert all(abs(e-x).lower()>bb(".03")for x in C)
F9=[V+[z]for V,z in zip(F6,CY6,strict=True)]
assert form(tr([[x**j for x in C9]for j in range(6)]+F9),9)[0]==9
for V,ci in zip(A9,C9,strict=True):check(sum(V,start=Z)-ci)
@lru_cache(None)
def phi(T):
    if not T:return [O]*9
    return [prod(L,start=O)for L in zip(*([dot(a,phi(s))for a in A9]for s in T),strict=True)]
D9=[V+[z]for V,z in zip(F7,[he,e*he,e*e*he,e**3*he,delta,e*delta],strict=True)]
M6=tr(D9);r,ix,jp,_=form(M6,6)
assert r==6 and jp==list(range(6))
D6=tr(F9);r,iy,jj,_=form(D6,4)
assert r==4 and jj==list(range(4))
cnt=0
for n in range(1,8):
    for T in tree["trees"](n):
        f=[v-bb(Q(n,tree["den"](T)))*x**(n-1)for v,x in zip(phi(T),C9,strict=True)]
        check(f[8]-dot(theta,f[:8]))
        A=solve([M6[i]for i in ix[:6]],[f[i]for i in ix[:6]])
        for y,L in zip(f,M6,strict=True):check(y-dot(A,L))
        if n<=6:
            a=solve([D6[i]for i in iy[:4]],[f[i]for i in iy[:4]])
            for z,L in zip(f,D6,strict=True):check(z-dot(a,L))
        cnt+=1
assert cnt==85
assert bb("-.018855")<a9[5]<bb("-.018854")
cubic=((),())
check(phi((cubic,))[-1]-e**3/3-he)
assert bb(".001663")<he<bb(".001664")
print("Actual ninth at 14/15 with self -1/15: live h, original zero-output donor tapped, literal F6/F7=4/6 and detector rank9.")
