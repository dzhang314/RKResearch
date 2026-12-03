#!/usr/bin/env python3
"""Check the two actual primitive-ledger polynomials and the exact projection."""
import json
from math import prod
from pathlib import Path
from sys import argv

assert argv[1:] in ([], ['direct'])
data = json.loads(Path(__file__).with_name('form.json').read_text())

def construct(C, I, div, scales):
    b,c,z,r,x = C.gens()
    a = C.constant(1)
    T=(a,b,c)
    rest=tuple(tuple(t for j,t in enumerate(T) if j!=i) for i in range(3))
    h=tuple(t*(t-u)*(t-w) for t,(u,w) in zip(T,rest))
    H=prod(h)
    pi=lambda u,w:-3*z*z+5*(u+w)*z-10*u*w
    O=tuple(pi(u,w) for u,w in rest)
    A=tuple(div(H,Ht)*ot for Ht,ot in zip(h,O))
    D=(A[2],r*A[2],-A[0]-r*A[1])
    U=sum(Dt*(x-u)*(x-w)*div(H,(t-u)*(t-w))
          for Dt,t,(u,w) in zip(D,T,rest))
    def read(f):
        return sum(I(f,t)*prod(D[j] for j in range(3) if j!=i)
                   *(z-u)*(z-w)*div(H,h[i])
                   for i,(t,(u,w)) in enumerate(zip(T,rest)))
    F=read(x*(x-z)*prod(x-t for t in T))
    G=read(x*(x-z)*U)
    b0=b*b*c*c*(b-1)**4*(c-1)**4*(b-c)**4
    f0=b0*O[2]
    g0=b0*b*c*(b-1)**3*(c-1)**3*(b-c)**3*O[2]
    p0=c*O[0]*O[1]*O[2]**2*(z-1)**2*(z-b)**2*(z-c)**2*(b-1)**6*b**7
    return F,G,f0,g0,p0

def make(dec,k,scale):
    return dec(((*m,0),n*scale,d) for m,n,d in data[k])

if argv[1:]!=['direct']:
    from flint import fmpq_mpoly_ctx
    C=fmpq_mpoly_ctx.get(('b','c','z','rho','x'))
    def integral(f,t):
        return sum(C.from_dict({(i,j,k,l,0): n/(m+1)})*t**(m+1)
                   for (i,j,k,l,m),n in f.to_dict().items())
    def div(f,g):
        q,r=divmod(f,g)
        assert r.is_zero()
        return q
    from flint import fmpq
    dec=lambda t:C.from_dict({m:fmpq(n,d) for m,n,d in t})
    F,G,f0,g0,p0=construct(C,integral,div,1)
    Fs,Gs=div(F,f0),div(G,g0)
    assert Fs==make(dec,'F',1) and Gs==make(dec,'G',1)
    assert div(Fs.resultant(Gs,3),p0)==make(dec,'P',1)
else:
    # No FLINT in direct: exact sparse integer polynomial arithmetic, a
    # primitive with a common 60 multiple, and a subset-expansion determinant.
    ZERO=(0,)*5
    class Z:
        def __init__(self,u=0):
            if isinstance(u,Z): self.a=u.a
            elif isinstance(u,int): self.a={ZERO:u} if u else {}
            else: self.a={m:c for m,c in u.items() if c}
        def __eq__(s,t): return s.a==Z(t).a
        def __neg__(s): return Z({m:-c for m,c in s.a.items()})
        def __add__(s,t):
            o=s.a.copy()
            for m,c in Z(t).a.items(): o[m]=o.get(m,0)+c
            return Z(o)
        __radd__=__add__
        def __sub__(s,t): return s+-Z(t)
        def __rsub__(s,t): return Z(t)+-s
        def __mul__(s,t):
            o={}; q=Z(t).a
            for (a,b,c,d,e),u in s.a.items():
                for (A,B,C,D,E),v in q.items():
                    m=(a+A,b+B,c+C,d+D,e+E)
                    o[m]=o.get(m,0)+u*v
            return Z(o)
        __rmul__=__mul__
        def __pow__(s,n):
            assert n>=0
            a=Z(1)
            while n:
                if n%2: a=a*s
                n//=2
                if n: s=s*s
            return a
        @classmethod
        def constant(cls,x): return cls(x)
        @classmethod
        def gens(cls):
            return tuple(cls({tuple(int(i==j) for i in range(5)):1}) for j in range(5))
    def integral60(f,t):
        assert all(60%(m+1)==0 for i,j,k,l,m in f.a)
        return sum(Z({(i,j,k,l,0):n*(60//(m+1))})*t**(m+1)
                   for (i,j,k,l,m),n in f.a.items())
    def div(f,g):
        acc=Z()
        h=max(g.a); d=g.a[h]
        while f.a:
            k=max(f.a); n=f.a[k]
            j=tuple(a-b for a,b in zip(k,h))
            assert min(j)>=0 and n%d==0
            w=Z({j:n//d})
            acc+=w
            f-=w*g
        return acc
    def dec(data):
        d={}
        for m,n,k in data:
            assert n%k==0
            d[m]=n//k
        return Z(d)
    F,G,f0,g0,p0=construct(Z,integral60,div,60)
    Fs,Gs=make(dec,'F',60),make(dec,'G',60)
    assert F==f0*Fs and G==g0*Gs
    def rho_coeff(f,k):
        return Z({(i,j,m,0,o):n for (i,j,m,l,o),n in f.a.items() if l==k})
    fc=[rho_coeff(Fs,k) for k in (2,1,0)]
    gc=[rho_coeff(Gs,k) for k in (3,2,1,0)]
    rows=[[Z()]*i+fc+[Z()]*(2-i) for i in range(3)]
    rows+=[[Z()]*i+gc+[Z()]*(1-i) for i in range(2)]
    ds=[Z(1)]+[Z() for _ in range(31)]
    for m in range(1,32):
        cols=[i for i in range(5) if m>>i&1]
        k=len(cols)-1
        ds[m]=sum((-1)**(k-j)*rows[k][i]*ds[m^(1<<i)] for j,i in enumerate(cols))
    assert ds[-1]==p0*make(dec,'P',60**5)

bounds={'F':(7,3,5,2),'G':(8,3,7,3),'P':(7,7,15,0)}
for k,t in sorted(data.items()):
    assert tuple(max(m[i] for m,n,d in t) for i in range(4))==bounds[k]
    print(k,'exact quotient degrees',bounds[k],'coefficients',len(t))
print('Exact pure and signed primitive coefficients and padded projection identity verified.')
