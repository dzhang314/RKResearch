"""Two genuine exterior first-late scalar branches for the actual shared fifth cross."""
from pathlib import Path
import os, sys, runpy
from hashlib import sha256
from math import prod
from itertools import combinations
from sympy import QQ,Poly,Rational as Q, Matrix, expand, factor, gcd, interpolate,symbols
from flint import arb,ctx,fmpq
ctx.prec=960
repo=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
source=repo/'erk12-f8-separated-endpoint-cubic-origin-after-both-ten'/'mesh.py'
assert sha256(source.read_bytes()).hexdigest()=="50b14e5f3ca50b8a82e8414f345421cd6203f2e220f1582a1967c96ab9119aa4"
sys.path.insert(0,str(source.parent))
gram=runpy.run_path(str(source))['gram']
ctx.prec=960
X,g,W0=gram()
X=list(map(Q,X));g=list(map(Q,g))
T,v=symbols('T v')
M=Matrix([[u,u*u,u**3,u/r]for u,r in zip(X,g)])
assert M.det()==Q(2618,5389427745)
Y=M.inv()*Matrix([t**4 for t in X])
R=M.inv()*Matrix([t*t/r for t,r in zip(X,g)])
U=sum(Y[i]*v**(i+2)/(i+2)for i in range(3))-v**5/5
V=sum(R[i]*v**(i+2)/(i+2)for i in range(3))
def interp4(h):
    return interpolate([(0,0)]+[(u,r*h.subs(v,u))for u,r in zip(X[:3],g[:3])],v)
A=interp4(U);B=interp4(V)
q=(g[3]*U-A).subs(v,X[3]);p=(g[3]*V-B).subs(v,X[3])
assert (q,p)==(Q(-285923,61518366000),Q(2057,1139229000))
C=factor(p*U-q*V); D=factor(p*A-q*B)
J=sum(Q(j,132)*T**i for i,j in enumerate([-1,20,-120,300,-330,132]))
Q4=10**7*(sum(Q(t)*T**j for j,t in enumerate(W0))-J)
assert gcd(J,Q4)==1
E=T*(T-1)*prod(T-t for t in X)

def bare(f):
    c=Poly(f,T)
    return sum(c.nth(j)*sum(v**k/Q(j-k)for k in range(j))for j in range(1,c.degree()+1))
F=factor((Q4.subs(T,v)*bare(E*J)-J.subs(T,v)*bare(E*Q4))*C+J.subs(T,v)*D)
Z=3603619*v*v-5893700*v-146055
assert expand(F-Q(187,16173116903034000000)*v*(3*v-2)*(3*v-1)*(10*v-1)**2*(39*v-5)*Z)==0
assert Q4.diff(T,5)==0
print("Exact original χ-free fifth projection; guarded collision-free quadratic, J5/Q4 gcd one")
def a(q):
    q=Q(q);return arb(fmpq(int(q.p),int(q.q)))
def ev(c,x):
    y=arb(0)
    for k in c[::-1]:y=y*x+k
    return y
def ac(p,x):
    return ev([a(k)for k in Poly(p,x).all_coeffs()[::-1]],T0)
disc=arb(5893700)**2+4*arb(3603619)*146055
old=[(arb(5893700)-disc.sqrt())/(2*3603619),(arb(5893700)+disc.sqrt())/(2*3603619)]
for j,T0 in enumerate(old):
    q=ac(Q4,T);assert 0 not in q
    eps=-ac(J,T)/q
    assert 0 not in eps
    seq=(((-25,-24),(202,205),(459,461),(713,718),(908,912)),((143,146),(390,394),(667,669),(890,894),(1659,1661)))[j]
    W=[a(Poly(J,T).nth(i))+eps*a(Poly(Q4,T).nth(i))for i in range(6)]
    roots=[]
    for l,h in seq:
        l,h=fmpq(l,1000),fmpq(h,1000)
        g0,g1=ev(W,arb(l)),ev(W,arb(h));assert g0*g1<0
        for _ in range(350):
            m=(l+h)/2;k=ev(W,arb(m));assert 0 not in k
            if g0*k>0:l,g0=m,k
            else:h,g1=m,k
        roots.append(arb(arb((l+h)/2),arb((h-l)/2)))
    assert roots[0 if j==0 else 4].overlaps(T0)
    if j==0:assert roots[0]<0 and all(0<x<1 for x in roots[1:])
    else:assert roots[4]>1 and all(0<x<1 for x in roots[:4])
    Qused=[arb(0),arb(1)]+list(map(a,X))+roots
    assert all(abs(x-y)>a('0.0009')for x,y in combinations(Qused,2))
    # Exact cardinal live guards independent of the low receiver reconstruction.
    kernel=runpy.run_path(str(source.parent/'kernel.py'))
    fun=kernel['nodal']; I=kernel['integ']; Q1=lambda n=0:arb(n)
    B=[I(fun(Qused[:i]+Qused[i+1:],Q1),Q1)for i in range(len(Qused))]
    assert all(0 not in b for b in B)
    print("Certified signed/exterior scalar fibre",j+1,"first late",T0.str(17),"Gram scale",eps.str(17),"five simple real roots; all genuine cardinal numerators live")
