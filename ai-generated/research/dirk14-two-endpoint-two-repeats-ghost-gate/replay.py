"""Exact outer enclosures of the two early real ghost quadratics."""
from itertools import combinations,permutations
from sympy import Poly,Symbol,Rational,QQ
from flint import fmpq,fmpq_poly,arb,arb_poly,ctx
ctx.prec=384
q=fmpq
U=fmpq_poly([0,1]);B=U*U-1
L=U**6-q(495,429)*U**4+q(135,429)*U**2-q(5,429)
H=B*L
I=lambda p:sum((v/(i+1)for i,v in enumerate(p.coeffs())if i%2==0),q(0))
assert all(not I(H*U**i)for i in range(6))
K=fmpq_poly([I(fmpq_poly(H.coeffs()[i+1:]))for i in range(H.degree())])
assert H.gcd(K).degree()==0
X=Symbol('X')
LQ=Poly(429*X**6-495*X**4+135*X**2-5,X,domain=QQ)
vv=LQ.intervals(eps=Rational(1,10**67))
assert len(vv)==6 and all(m==1 for _,m in vv)
r=[]
for (a,b),m in vv:
    a,b=q(str(a)),q(str(b))
    assert -1<a<b<1 and L(a)*L(b)<0
    r.append(arb((a+b)/2)+arb(0,(b-a)/2))
assert all(x<y for x,y in zip(r,r[1:]))
def cv(p):return arb_poly([arb(a)for a in p.coeffs()])
BB=arb_poly([-1,0,1])
V=arb_poly([0,1])
kap,hp=cv(K),cv(H.derivative())
w=[kap(z)/hp(z)for z in r]
assert all(z>0 for z in w)
def product(x):
    u=arb(1)
    for v in x:u*=v
    return u
SIGNS=[((-1)**sum(p[i]>p[j]for i in range(4)for j in range(i+1,4)),p)for p in permutations(range(4))]
def det(A):
    return sum((w*product(A[i][v]for i,v in enumerate(ls))for w,ls in SIGNS),arb(0))
J=lambda p,b:(p.integral()(1)-p.integral()(b))/2
results=[]
for i,j in combinations(range(6),2):
    b,c=r[i],r[j]
    C=BB*arb_poly([-b,1])*arb_poly([-c,1])
    ww=[w[k]*(r[k]+1)*product(r[k]-r[l]for l in range(6)if l not in (i,j))for k in (i,j)]
    g=[]
    for ell in range(2):
        u=[arb(0)]*3
        for v,W in zip((b,c),ww):
            A,J0=J(V**(ell+1)*C,v),J(V**ell*C,v)
            u[0]+=W*v*A
            u[1]-=W*(A+v*J0)
            u[2]+=W*J0
        g.append(u)
    f,k=g
    A=[[f[2],f[1],f[0],0],[0,f[2],f[1],f[0]],
       [k[2],k[1],k[0],0],[0,k[2],k[1],k[0]]]
    rs=det(A)
    assert abs(rs)>arb(q(1,10**30)),(i,j,rs)
    results.append('+' if rs>0 else '-')
assert len(results)==15
print("Six exact Lobatto orthogonality moments, six proper root isolators and all six live effective weights.")
print("All 15 original first-two effective label pairs: their two quadratics have nonzero resultant, |resultant| > 10^-30.")
print("Resultant signs in lexicographic effective-label pair order:",''.join(results))
sg=[]
for i,j in permutations(range(6),2):
    b,c=r[i],r[j]
    C=BB*arb_poly([-b,1])*arb_poly([-c,1])
    Y=[J(V**l*C,c)for l in range(3)]
    d=Y[0]*Y[2]-Y[1]*Y[1]
    assert abs(d)>arb(q(1,10**30)),(i,j,d)
    sg.append('+' if d>0 else '-')
assert len(sg)==30
print("All 30 original ordered b,c ghost-flat two-integral determinants have |determinant| > 10^-30.")
print("Ghost-flat signs in lexicographic ordered-pair order:",''.join(sg))
