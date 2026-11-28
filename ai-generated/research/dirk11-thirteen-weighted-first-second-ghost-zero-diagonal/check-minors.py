"""Exact rational-function verification of the ordinary squared-diagonal span.

The generic elimination of mu is a proof in Q(p,ell,t); the source note
justifies contraction to the primitive irreducible first-driver polynomial,
so its coefficient loss is not a missing actual chart.
"""
from sympy.polys.fields import field
from sympy import QQ
from itertools import combinations
import time
start=time.monotonic()
F,p,l,t=field('p l t',QQ)
def tick(*s):print(round(time.monotonic()-start,3),*s,flush=True)
mu_coeff=t*(t-4)*(p*(t-3)-6)
ell_coeff=2*t*(p*(t-9)-15)
constant=6*(p+1)+(5*p+6)*t-p*t*t
mu=-(constant+ell_coeff*l)/mu_coeff
r=(1-mu*t)/(1-l*t)
lam=F(1)/4-l
B1=l-mu
def v(x):return F(x)
def trim(a):
    while a and not a[-1]:a.pop()
    return a
def plus(a,b):
    u=[v(0)]*max(len(a),len(b))
    for i,x in enumerate(a):u[i]+=x
    for i,x in enumerate(b):u[i]+=x
    return trim(u)
def sc(a,b):return trim([x*b for x in a])
def diff(a,b):return plus(a,sc(b,-1))
def mul(a,b):
    u=[v(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):u[i+j]+=x*y
    return trim(u)
def ev(a,x):
    z=v(0)
    for u in reversed(a):z=z*x+u
    return z
def I(a):return [v(0)]+[u/(i+1) for i,u in enumerate(a)]
def rem(a,b):
    a=a[:];d=len(b)-1
    assert b[-1]==1
    for j in range(len(a)-1,d-1,-1):
        for i in range(d): a[j-d+i]-=a[j]*b[i]
    return a[:d]+[v(0)]*max(0,d-len(a))
def divlin(a,x):
    a=a[:]
    for j in range(len(a)-1,0,-1):a[j-1]+=x*a[j]
    assert not a[0]
    return a[1:]
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*a*det([[e for k,e in enumerate(row) if k!=j] for row in M[1:]])
               for j,a in enumerate(M[0]))
X=[v(0),v(1)]; xm=[v(-1),v(1)]
P=[v(0),p*p/(p+6),p,v(1)]
B=[-mu,l]
C=sc(diff(mul([-2*p,8*p+6],B),sc(mul(X,xm),p)),1/(10*(2*p+3)))
R=sc(diff(I(P),mul(B,P)),1/lam)
assert R[0]==0 and R[-1]==1 and len(R)==5
S=R[1:]
T4=mul(xm,S)
Pg=plus(P,sc(S,lam/B1))
LR=diff(mul(xm,B),sc(C,1+t))
D=divlin(LR,r)
assert len(D)<=2
tick('true first-ghost relation; linear D recovered')
delta=diff(I(R),I(mul(X,R)))
W=diff(mul(xm,I(I(P))),sc(I(I(I(P))),2+t))
J=mul(mul(Pg,[-r,v(1)]),mul(D,D))
dc,wc,jc=[rem(Q,T4) for Q in [delta,W,J]]
tick('all four-sample remainders computed')
# Clear each entire column with a nonzero polynomial before taking
# the 3×3 minors. This avoids fraction-field gcds in their expansions.
from flint import fmpq_mpoly_ctx,fmpq
from math import prod
C=fmpq_mpoly_ctx.get(('p','l','t'))
def lift(v):
    return C.from_dict({key:fmpq(str(value)) for key,value in v.items()})
def clear(vec):
    dn=[lift(a.denom) for a in vec]
    assert all(dn)
    return [lift(a.numer)*prod(v for j,v in enumerate(dn) if j!=i)
            for i,a in enumerate(vec)]
cols=list(map(clear,[dc,wc,jc]))
M=list(zip(*cols))
for i in combinations(range(4),3):
    assert det([M[j] for j in i])==0
    tick('identically zero cleared ordinary minor',i)
assert any(cols[0][i]*cols[1][j]-cols[0][j]*cols[1][i]!=0
           for i,j in combinations(range(4),2))
print('All four exact minors zero over Q(p,l,t).',flush=True)
