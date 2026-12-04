"""Exact primary projections for the seven-live endpoint zero branch."""
import sympy as sp
x,t,a,b=sp.symbols("x t a b")
Q=x**3-sp.Rational(12,7)*a*x*x+sp.Rational(6,7)*a*a*x-sp.Rational(4,35)*a**3
J=x*Q
P=sp.Poly(J.subs(x,1-(1-b)*t),t)
R=[sum(v/sp.Rational(k[0]+j+2) for k,v in P.terms()) for j in (0,1)]
D3=4*a**3-30*a**2+60*a-35
D5=4*a**5+43*a**4+124*a**3-70*a**2-1960*a+1715
res=sp.resultant(*R,b)
assert sp.cancel(res+(a-1)**4*D3*D5/sp.Integer(1751058303750000))==0
beta=sp.Rational(1,4)+sp.Rational(5,16)*a-sp.Rational(53,392)*a*a-sp.Rational(99,3920)*a**3-sp.Rational(1,980)*a**4
for d,g,w in ((3,D3,sp.Integer(1)),(5,D5,beta)):
    assert sp.Poly(g,a,domain=sp.QQ).is_irreducible
    r=sp.CRootOf(g,0); K=sp.QQ.algebraic_field(r)
    P0,P1=(sp.Poly(v.subs(a,r),b,domain=K) for v in R)
    assert P0.gcd(P1).monic()==sp.Poly(b-w.subs(a,r),b,domain=K)
print("endpoint primary resultant: (a-1)^4 D3 D5; exact field receiver gcds",flush=True)
from flint import fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from itertools import permutations,combinations
p=10000000141
assert fmpz(p).is_prime()
R=fmpz_mod_poly_ctx(p)
P=R([1715,-1960,-70,124,43,4]).monic()
assert P.degree()==5 and P.is_irreducible()
F=fq_default_ctx(modulus=P)
A=fq_default_poly_ctx(F)
a=F.gen()
def q(n,d=1):return F(n)*pow(d,-1,p)
beta=q(1,4)+q(5,16)*a-q(53,392)*a*a-q(99,3920)*a**3-q(1,980)*a**4
X=A.gen()
Q=X**3-q(12,7)*a*X**2+q(6,7)*a*a*X-q(4,35)*a**3
J=X*Q
def primitive(P):
    return A([F.zero()]+[v*pow(i+1,-1,p) for i,v in enumerate(P.coeffs())])
L=primitive(X*(X-a)*J)
M=primitive((1-X)*(X-beta)*J)
B,L0=divmod(L,X**3*(X-a)**2)
G,M0=divmod(M(1)-M,(X-1)**2*(X-beta)**2)
assert not L0 and not M0 and B.degree()==2 and G.degree()==3
assert B[2]==q(1,7) and G[3]==q(1,7)
B,G=B/B[2],G/G[3]
print('paid last-stop factors',B.degree(),G.degree(),flush=True)
def c(v):return {(0,0):v} if v else {}
def plus(P,Q):
    O=P.copy()
    for k,v in Q.items():O[k]=O.get(k,F.zero())+v
    return {k:v for k,v in O.items() if v}
def times(P,Q):
    O={}
    for (i,j),v in P.items():
        for (m,n),w in Q.items():
            k=(i+m,j+n);O[k]=O.get(k,F.zero())+v*w
    while O and max(O)[0]>=2:
        i,j=max(O);z=O.pop((i,j))
        for k in range(2):
            a0=(i-2+k,j);O[a0]=O.get(a0,F.zero())-z*B[k]
    while O and max(O,key=lambda v:v[1])[1]>=3:
        i,j=max(O,key=lambda v:v[1]);z=O.pop((i,j))
        for k in range(3):
            a0=(i,j-3+k);O[a0]=O.get(a0,F.zero())-z*G[k]
    return {k:v for k,v in O.items() if v}
def scale(P,v):return {k:v*w for k,w in P.items() if v*w}
E=Q*(X-a)*(X-beta)
W=[{} for _ in range(E.degree()+3)]
for k,v in enumerate(E.coeffs()):
    W[k]=plus(W[k],{(1,1):v})
    W[k+1]=plus(W[k+1],{(1,0):-v,(0,1):-v})
    W[k+2]=plus(W[k+2],c(v))
M=[]
for i in range(5):
    row=[]
    for j in range(3):
        z={}
        for k,v in enumerate(W):z=plus(z,scale(v,q(1,(k+i+j+2)*(k+i+j+3))))
        row.append(z)
    M.append(row)
basis=[(i,j) for i in range(2) for j in range(3)]
def solve(A):
    A=[r[:] for r in A]
    v=F.one()
    for j in range(len(A)):
        k=next((k for k in range(j,len(A)) if A[k][j]),None)
        if k is None:return F.zero()
        if k!=j:A[j],A[k]=A[k],A[j];v=-v
        z=A[j][j];v*=z
        for i in range(j+1,len(A)):
            w=A[i][j]/z
            for l in range(j+1,len(A)):A[i][l]-=w*A[j][l]
    return v
for rows in combinations(range(5),3):
    D={}
    for perm in permutations(range(3)):
        sg=(-1)**sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))
        v=times(times(M[rows[0]][perm[0]],M[rows[1]][perm[1]]),M[rows[2]][perm[2]])
        D=plus(D,scale(v,F(sg)))
    cols=[times(D,{e:F.one()}) for e in basis]
    N=solve([[C.get(e,F.zero()) for C in cols] for e in basis])
    if N:
        assert rows==(0,1,2) and [int(v) for v in N.to_list()]==[9973499187,5150353747,4856167818,5572964735,1177706020]
        print('six-dimensional receiver algebra: actual (0,1,2) minor norm is a unit',flush=True)
        break
else:assert False
