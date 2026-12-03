#!/usr/bin/env python3
from itertools import combinations
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx, nmod_poly

p=103
X=fmpq_poly([0,1])
C=35*X**3-60*X**2+30*X-4
assert all((X**k*C).integral()(1)==0 for k in (1,2,3))
L0=(5*X-2)*(7*X-6)
L1=X*(30*X**2-35*X+8)
assert 6*(X*(X-1)*C).integral()==X**2*(X-1)**2*L0
assert 6*(X**2*(X-1)*C).integral()==X**2*(X-1)**2*L1

def jac(n):
    h=(X*(1-X))**(n+1)
    for _ in range(n):h=h.derivative()
    f,rem=divmod(h,X*(1-X)); assert rem.is_zero()
    f/=f[n]
    assert all((X*(1-X)*X**k*f).integral()(1)==0 for k in range(n))
    return nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in f],p)

A,B=jac(6),jac(7)
F=fq_default_ctx(p,2,'w')
K=fq_default_poly_ctx(F); x=K.gen()
S=[s for s,m in (35*x**3-60*x**2+30*x-4).roots()]
assert len(S)==3 and len(set(S))==3 and all(s!=0 and s!=1 for s in S)

def ev(f,t):
    return sum((K(int(c))*t**j for j,c in enumerate(f)),K(0))

def det(M):
    return (M[0][0]*(M[1][1]*M[2][2]-M[2][1]*M[1][2])
            -M[0][1]*(M[1][0]*M[2][2]-M[2][0]*M[1][2])
            +M[0][2]*(M[1][0]*M[2][1]-M[2][0]*M[1][1]))

def extend(d):
    F0=fq_default_ctx(p,2*d,'w')
    K0=fq_default_poly_ctx(F0)
    gen=next(a for a,m in K0([int(c) for c in F.modulus()]).roots())
    emb=lambda z:sum((F0(int(c))*gen**j for j,c in enumerate(z.to_list())),F0(0))
    embpoly=lambda f:K0([emb(c) for c in f])
    return K0,emb,embpoly

fibre_count=0
total=0
degs=[]
for i,j in combinations(range(3),2):
    chi=[F(1),S[i],S[j]]
    R=[[ev(A,x*s),ev(B,x*s),x*s*ev(B,x*s)] for s in chi]
    D=det(R)
    g,rem=divmod(D,x**3)
    assert rem.is_zero() and g.degree()==18 and g[0]!=0
    h=g
    for k,l in combinations(range(3),2):
        h=h.gcd(R[k][0]*R[l][1]-R[l][0]*R[k][1])
    assert h.is_one()
    fs=g.factor()[1]
    assert all(m==1 for f,m in fs)
    degs.append(sorted(f.degree() for f,m in fs))
    total+=g.degree()
    for f,_ in fs:
        K0,emb,embpoly=extend(f.degree())
        a=next(root for root,m in embpoly(f).roots())
        y=K0.gen()
        marks=[a*emb(s) for s in chi]
        AA=K0([int(c) for c in A]); BB=K0([int(c) for c in B])
        v=[(AA(c),BB(c)) for c in marks]
        k,l,d=next((k,l,d) for k,l in combinations(range(3),2)
                   if (d:=v[k][0]*v[l][1]-v[l][0]*v[k][1])!=0)
        eta=(-marks[k]*v[k][1]*v[l][1]+marks[l]*v[l][1]*v[k][1])/d
        mu=(-marks[l]*v[l][1]*v[k][0]+marks[k]*v[k][1]*v[l][0])/d
        H=(y+mu)*BB+eta*AA
        assert H.degree()==8 and H.gcd(H.derivative()).is_one()
        assert all(H(c)==0 for c in marks) and H(0)!=0 and H(1)!=0
        W=H(a*y)
        for s in chi:
            W,rem=divmod(W,y-emb(s))
            assert rem.is_zero()
        l0=(5*y-2)*(7*y-6)
        l1=y*(30*y*y-35*y+8)
        G=sum((H[k0]*a**k0*l1**k0*l0**(8-k0) for k0 in range(9)),K0(0))
        assert W.gcd(G).is_one()
        fibre_count+=1

assert sorted(degs)==[[1,1,2,3,11],[1,1,2,3,11],[1,1,3,4,4,5]]
assert (fibre_count,total)==(16,54)
print('three normalized degree-18 axes; 16 residue fibres representing 54 points')
print('unit monic-pencil pivot, squarefree hull and reverse prior homogeneous gcd 1 in every fibre')
