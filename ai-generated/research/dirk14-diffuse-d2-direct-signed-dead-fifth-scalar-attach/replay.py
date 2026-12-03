#!/usr/bin/env python3
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from hashlib import sha256
import runpy
import sympy as S
from flint import arb,ctx
ctx.dps=150

R=Path(__file__).resolve().parents[1]
D=R/"dirk14-diffuse-d2-direct-signed-dead-fifth-raw-origin-seven"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="d2f75d28a7077cd4b51ec9e788d101268ed85f56010db79d1109a57d25573360"
for line in M.read_text().splitlines():
    hh,ff=line.split(maxsplit=1)
    assert sha256((D/ff).read_bytes()).hexdigest()==hh
with redirect_stdout(StringIO()) as cap:
    C=runpy.run_path(str(D/"replay.py"))
assert cap.getvalue()==(D/"expected.txt").read_text()

Y=C["Y"];Q=S.Rational
eta=Q("13/50");b=Q("19/25")
t,g,A,P,G,lam=[C[k]for k in ("t","g","A","P","marks","b")]
gamma=Q(1,6)
def poly(p):return S.Poly(p,Y,domain=S.QQ)
def hull(xs):return poly(S.prod(Y-x for x in xs))
def integ(p,j=0):return sum(p.nth(i)/Q(i+j+1)for i in range(p.degree()+1))
def dd(p):
    return poly(sum(Y**i*sum(p.nth(k)/Q(k-i)for k in range(i+1,p.degree()+1))for i in range(p.degree())))
early=[eta*t[j]for j in (1,2,3,5)]
dead=eta*t[4];assert lam.subs(Y,t[4])==0
B2=hull([1,b]);H4=hull(early);Z=poly(Y)*H4*B2
O=[Z*poly(Y**j)for j in range(6)]
Iv=list(map(dd,O))
m0=[[integ(p,j)for p in O]for j in (0,1)]
m0.extend([[x*I.eval(x)-early[0]*I.eval(early[0])for I in Iv]for x in early[1:]])
mat=S.Matrix([r[:5] for r in m0])
assert mat.det()!=0
a=mat.inv()*S.Matrix([-r[5]for r in m0])
R5=poly(Y**5+sum(c*Y**i for i,c in enumerate(a)))
Omega=Z*R5;I=dd(Omega)
assert Omega.degree()==12 and R5.degree()==5
B0=early[0]*I.eval(early[0]);K=-gamma*t[4]*B0
assert K and all(x*I.eval(x)==B0 for x in early)
assert integ(Omega)==integ(Omega,1)==0
assert -integ(Omega,2)!=0
assert Omega.gcd(Omega.diff()).degree()==0 and Omega.eval(dead)!=0
Phi=poly(Y)*H4*R5*poly(Y-dead)
assert Phi.degree()==11 and Phi.gcd(Phi.diff()).degree()==0
HH=lambda x:K/(B2.eval(x)*Phi.diff().eval(x))
WW=lambda x:I.eval(x)/Omega.diff().eval(x)
ws=[WW(0)-HH(0)/g[6],WW(early[0]),WW(early[1]),WW(early[2]),Q(0),WW(early[3]),HH(0)/g[6]]
hh=[Q(0),HH(early[0]),HH(early[1]),HH(early[2]),HH(dead),HH(early[3]),HH(0)]
assert hh[4] and hh[6] and ws[4]==0 and all(ws[i] for i in (0,1,2,3,5,6))
assert ws[0]+ws[6]==WW(0)
assert all(w*g0==h*lam.subs(Y,z)for w,g0,h,z in zip(ws,g,hh,t))
M=[[eta*ws[i]*u/ws[j] if ws[j] else (Q("3/17") if i==5 else Q("9/19") if i==6 else u)
    for j,u in enumerate(r)]for i,r in enumerate(A)]
count=0
for i,row in enumerate(M):
    assert len(row)==i+1
    for j,p in enumerate(P):
        target=ws[i]*t[i]**(j+1)/(j+1)+hh[i]*p.subs(Y,t[i])
        assert sum(c*ws[k]*t[k]**j for k,c in enumerate(row))==eta*target
        count+=1
    for j,p in enumerate(G):
        target=hh[i]*p.subs(Y,t[i])
        assert sum(c*ws[k]*g[k]*t[k]**j for k,c in enumerate(row))==eta*target
        count+=1
assert count==70 and all(M[j][4]*hh[4] for j in (5,6)) and M[6][6]==0

def B(x):
    x=Q(x)
    return arb(int(x.p))/int(x.q)
def f(p,t):
    c=arb(0)
    for j in range(p.degree(),-1,-1):c=c*t+B(p.nth(j))
    return c
rt=R5.intervals(eps=Q(1,10**86))
assert len(rt)==5 and all(m==1 for x,m in rt)
tail=[B(x[0]).union(B(x[1]))for x,m in rt]
Xs=[B(0),B(1),B(b),*map(B,early),*tail]
allx=[*Xs,B(dead)]
assert all(abs(x-z)>B(".016")for i,x in enumerate(allx)for z in allx[:i])
W=[f(I,x)/f(Omega.diff(),x)for x in Xs]
assert all(abs(w)>B("7e-7")for w in [*W[1:],B(ws[0]),B(ws[6])])
assert any(w<0 for w in (B(ws[0]),B(ws[6]),*W[1:])) and any(w>0 for w in W)
liveh=[B(0),B(dead),*map(B,early),*tail]
h=[B(K)/(f(B2,x)*f(Phi.diff(),x)) for x in liveh]
assert len(h)==11 and all(abs(v)>B("1e-9") for v in h)
for j in range(14):
    err=sum(w*x**j for x,w in zip(Xs,W))-B(Q(1,j+1))
    assert 0 in err and abs(err)<B("1e-50")
for j in range(10):
    err=sum(u*f(B2,x)*x**j for u,x in zip(h,liveh))
    assert 0 in err and abs(err)<B("1e-50")
fail=sum(w*x**14 for x,w in zip(Xs,W))-B(Q(1,15))
assert 0 in fail+B(integ(Omega,2)) and (fail<0 or fail>0)
print("Exact rational signed hull, five simple real residual roots, distinct labels, individually live origin shares.")
print("All 14 scalar moments and ten old-h mark moments, with a strict scalar fifteenth failure.")
print("The dead fifth keeps a nonzero raw h; all 70 literal seven-prefix comparisons pass with the actual attached weights.")
print("The old orientation and the later causal rows are not paid. No ordinary-order or stage-bound claim.")
