"""Exact bivariate elimination on the guarded rank-one two-pole entrance."""
from math import comb,lcm
from flint import fmpz_mpoly_ctx, fmpz_poly
C=fmpz_mpoly_ctx.get(('e','q','X'))
e,q,X=C.gens()
def poly(cs,v):
    a=v*0
    for b in cs[::-1]:a=a*v+b
    return a
D=[-6,105,-560,1260,-1260,462]
DEN=[132,33,11,11,2]
NUM=[
    [21,-280,1260,-2520,2310,-792],
    [-70,1050,-5040,10500,-9900,3465],
    [105,-1680,8400,-18000,17325,-6160],
    [-210,3500,-18000,39375,-38500,13860],
    [35,-600,3150,-7000,6930,-2520],
]
B=132*poly(D,e)
J=[(132//a)*poly(v,e)for a,v in zip(DEN,NUM,strict=True)]+[B]
assert all(sum(J[i]*(lcm(*range(1,14))//(i+k+3))-e*J[i]*(lcm(*range(1,14))//(i+k+2))for i in range(6))==0 for k in range(5))
V=2*q*q-1
K=2-5*q*q
eta=[i*V-K for i in range(6)]
L=4*V
N=e*(2*V+q*(3*q*q-1))
P=C.constant(0)
for i in range(6):
    T=C.constant(1)
    for j,s in enumerate(eta):
        if i!=j:T*=s
    P+=T*sum(comb(m,i)*J[m]*N**(m-i)*L**(5-m)for m in range(i,6))*(L*X-N)**i

def eps(f):
    return C.from_dict({(i,j,0):sum(v for (r,s,k),v in f.terms() if r==i and s==j)
                          for i,j in {(r,s)for (r,s,k),v in f.terms()}})
def ip(f):
    d={}
    for (i,j,k),v in f.terms():
        t=(i,j,0)
        assert 2520%(k+1)==0
        d[t]=d.get(t,0)+v*(2520//(k+1))
    return C.from_dict(d)
E=eps(P)
G=ip(P*X*(X-e)*(2*X-e)*(2*X-e-q*e))
