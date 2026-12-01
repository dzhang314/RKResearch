#!/usr/bin/env python3
"""Certify the actual shared-endpoint old Jacobi contacts; no new block."""
from fractions import Fraction as F
import importlib.util
from hashlib import sha256
from pathlib import Path
from flint import arb, fmpq, ctx
from sympy import Poly, QQ, Rational as Q, sqrt, symbols, jacobi

ctx.prec=256
here=Path(__file__).resolve().parent
base=here.parent/"dirk14-degree-seven-c2-two-anchor-twelve-old-rank-loss"/"replay.py"
assert sha256(base.read_bytes()).hexdigest()=="7ec408c29eb0bfb7f8dc1a9a751b7ac1990376307a41188e155a939e1ffdc393"
S=importlib.util.spec_from_file_location("rank_loss",base)
old=importlib.util.module_from_spec(S)
S.loader.exec_module(old)
d=old.fixture()

t=symbols("t")
K=QQ.algebraic_field(sqrt(11))
sc=K.convert
p=lambda a:Poly(a,t,domain=K)
X=p(t); Z=p(0); O=p(1)
ev=lambda P,x:P.rep.eval(x)
J=lambda P:P.integrate()
c=lambda a:O.mul_ground(a)
P=p(t*(t**3-Q(12,7)*t*t+Q(6,7)*t-Q(4,35)))
C=p(t*(t-1)*(7*t-4)*(11*t*t-12*t+2)/77)
I,T,Jc=J(P),J(X*P),J(C)
S,Rho=J(X*(X-O)*P),J(X*C)
Lam=p(t*(t-1)*jacobi(6,1,1,2*t-1))
assert Lam.as_expr()==Lam.as_expr().subs(t,1-t).expand()
assert all((X**n*Lam).integrate().eval(1)==0 for n in range(6))

dd,mm=sc(Q(15,16)),sc(Q(825,401408))
ap=sc((9-sqrt(11))/14)
delta=mm-ev(P,dd)
Cd,ip=ev(C,dd),(dd-K.one)*delta
Ca,ii=ev(C,ap),-(ap-K.one)*ev(P,ap)
I0,T0=ev(Jc,ap),ev(I-T,ap)
den0=Cd*ii-Ca*ip
ad0=(ii*I0-Ca*T0)/den0
ap0=(Cd*T0-ip*I0)/den0
rh0=dd*Cd*ad0+ap*Ca*ap0-ev(Rho,ap)
al0=ev(S,ap)+rh0+dd*ip*ad0+ap*ii*ap0
assert rh0!=K.zero and al0*sc(65)+rh0*sc(56)==K.zero
lm=(K.one-ap)*rh0/ev(Lam,ap)
assert lm==sc((642863+193973*sqrt(11))/744544416) and lm

nodes=[c(dd),c(ap),X]
L1=[c(Cd),c(Ca),C]
L2=[c(ip),c(ii),-(X-O)*P]
L3=[x*(a.mul_ground(sc(121))+b.mul_ground(sc(65)))for x,a,b in zip(nodes,L1,L2)]
M=[L1,L2,L3]
rhs=[Jc,I-T,Rho.mul_ground(sc(121))-S.mul_ground(sc(65))]
def det(m):
    a,b,c=m
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
           -a[1]*(b[0]*c[2]-b[2]*c[0])
           +a[2]*(b[0]*c[1]-b[1]*c[0]))
den=det(M)
ds=[det([[rhs[i] if j==k else M[i][j] for j in range(3)]for i in range(3)])for k in range(3)]
nr=sum((x*a*b for x,a,b in zip(nodes,L1,ds)),start=Z)-Rho*den
N=(O-X)*nr-Lam.mul_ground(lm)*den
e0=X*(X-O)*(X-c(ap))
ga=N.exquo(e0**2).monic()
assert ga.degree()==8 and den.exquo(e0).degree()==3

def A(x):
    return arb(fmpq(str(x)))
def evalcoef(a,root):
    q=A(0)
    for v in a.to_list():q=q*root+A(v)
    return q
r11=A(11).sqrt()
r14=A(14).sqrt()
def ev_ball(g,u):
    v=A(0)
    for a in g.rep.to_list():
        v=v*u+evalcoef(a,r11)
    return v
def ball(lo,hi):
    return arb(fmpq(str((lo+hi)/2)),fmpq(str((hi-lo)/2)))
def sign(u):
    return 1 if u>0 else -1 if u<0 else 0

# Unique nonpolar root in a rational bracket, subsequently bisected.
lo,hi=F(6382,100000),F(6384,100000)
assert (Slo:=sign(ev_ball(ga,A(lo))))*sign(ev_ball(ga,A(hi)))==-1
assert sign(ev_ball(ga.diff(),ball(lo,hi)))!=0
for _ in range(96):
    mid=(lo+hi)/2
    sm=sign(ev_ball(ga,A(mid)))
    assert sm!=0
    if sm==Slo: lo=mid
    else: hi=mid
y=ball(lo,hi)
assert y>A(F(63829,1000000)) and y<A(F(63831,1000000))
assert sign(ev_ball(den,y))!=0
assert sign(ev_ball(ds[1],y))!=0 # actual tap into the old post-ninth quiet
xi=evalcoef(lm,r11)

# Actual hard linear solves at rows 11 and 12, with outward pivots.
# They certify existence by nonzero determinants, rather than approximate residuals.
X0=[evalcoef(x,r11+r14)for x in d["X"][:10]]
h0=[evalcoef(x,r11+r14)for x in d["h"][:10]]
q0=[evalcoef(x,r11+r14)for x in d["qv"][:10]]
for x in X0:
    assert sign(y-x)!=0
assert old.out(d["X"][9])==K.to_sympy(ap)
assert old.out(d["rho6"][9])==K.to_sympy(rh0)
rho0=evalcoef(rh0,r11)
assert sign(rho0)!=0

def gauss(M,b):
    n=len(M)
    rows=[[v for v in r]+([b[i]] if b is not None else [])for i,r in enumerate(M)]
    piv=[]
    for k in range(n):
        js=[j for j in range(k,n)if sign(rows[j][k])]
        assert js
        j=js[0]
        rows[k],rows[j]=rows[j],rows[k]
        p=rows[k][k]
        piv.append(p)
        rows[k]=[x/p for x in rows[k]]
        for i in range(k+1,n):
            u=rows[i][k]
            rows[i]=[a-u*z for a,z in zip(rows[i],rows[k])]
    if b is None:return piv
    out=[A(0)]*n
    for i in reversed(range(n)):
        out[i]=rows[i][-1]-sum((rows[i][j]*out[j]for j in range(i+1,n)),A(0))
    return out

def augmented_row(x,ix,with_jacobi):
    clocks=[X0[i]for i in ix]+[x]
    marks=[q0[i]for i in ix]+[A(0)]
    M=[[z**j for z in clocks]for j in range(6)]+[marks,[u*z for u,z in zip(marks,clocks)]]
    b=[x**(j+1)/(j+1)for j in range(6)]+[A(0),A(0)]
    mu=A(Q(56,65))
    M.append([z*z*f+mu*z**6 for z,f in zip(clocks,marks)])
    b.append(mu*x**7/7)
    if with_jacobi:
        M.append([z**6 for z in clocks])
        b.append(x**7/7+xi*ev_ball(Lam,x)/(1-x))
    return gauss(M,b)

idx1=[0,3,4,5,6,7,8,9]
w=augmented_row(y,idx1,False)
assert sign(w[-2])!=0
X0.append(y); q0.append(A(0)); h0.append(A(0))
z=A(F(7,8))
for x in X0:assert sign(z-x)!=0
w2=augmented_row(z,idx1+[10],True)
assert sign(w2[-2])!=0 # genuine causal control from the certified Jacobi row
X0.append(z); q0.append(A(0)); h0.append(A(0))
features=[[x**i for i in range(8)]+[h,x*h,q,x*q] for x,h,q in zip(X0,h0,q0)]
assert len(gauss(features,None))==12

# Literal first ten remain unchanged; the last two follow exact rooted
# induction because their actions on P5 and F6 are imposed in the solves.
pre=dict(d)
for lab in ("X","h","qv","rows"): pre[lab]=d[lab][:10]
pre["pure"]=(1,8,10)
assert old.census(pre)==85

print("old origin and co-site endpoint unchanged, with separate dirty and pure coordinate")
print("row 11 octic: unique root in [6382/100000, 6384/100000], all 9 raw pivots live")
print("row 12: all 10 causal hard pivots live; tap to row 11 nonzero")
print("square 12-feature decoder, actual old rank loss, and X*rho6=lambda*Lambda8 on all five pure sites")
