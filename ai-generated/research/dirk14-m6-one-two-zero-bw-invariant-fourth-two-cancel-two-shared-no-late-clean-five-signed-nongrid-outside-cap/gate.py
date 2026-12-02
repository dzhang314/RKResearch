"""Independent fixed-clock Sylvester-type 4x4 charge controls."""
from itertools import combinations,permutations
from math import isqrt,prod
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
D6=(1,-27,225,-825,1485,-1287,429)
def at(f,x,p):
    v=0
    for c in reversed(f):v=(v*x+c)%p
    return v
def poly(roots,p):
    f=[0,1]
    for t in roots:
        f=[((f[i-1] if i else 0)-t*(f[i] if i<len(f) else 0))%p
           for i in range(len(f)+1)]
    return f
def integral(f,p):
    return [0]+[v*pow(i+1,-1,p)%p for i,v in enumerate(f)]
def det(A,p):
    if direct:
        return sum((-1)**sum(pi[i]>pi[j] for i in range(4) for j in range(i+1,4))*
                   prod(row[j] for row,j in zip(A,pi)) for pi in permutations(range(4)))%p
    out=1
    for j in range(4):
        i=next((i for i in range(j,4) if A[i][j]%p),None)
        if i is None:return 0
        if i!=j:A[i],A[j],out=A[j],A[i],-out
        out=out*A[j][j]%p
        r=pow(A[j][j],-1,p)
        for i in range(j+1,4):
            w=A[i][j]*r%p
            A[i]=[(a-w*b)%p for a,b in zip(A[i],A[j])]
    return out%p
for p in (1237,202751,202987):
    assert p>13 and all(p%q for q in range(2,isqrt(p)+1))
    labs=tuple(q for q in range(p) if at(D6,q,p)==0)
    assert len(labs)==6 and 0 not in labs and 1 not in labs
    assert tuple(v*429%p for v in poly(labs,p)[1:])==tuple(v%p for v in D6)
    if not direct:
        from flint import fmpz_mod_poly_ctx
        R=fmpz_mod_poly_ctx(p)
        x=R([0,1])
    n=0;norm=1
    for ts in combinations(labs,4):
      for s in labs:
        if s in ts:continue
        if direct:
            p5,p6=integral(poly(ts,p),p),integral(poly(ts+(s,),p),p)
            C=tuple((at(p5,t,p),at(p6,t,p)) for t in ts)
        else:
            q5=x*prod(x-t for t in ts)
            q6=q5*(x-s)
            p5,p6=(R(integral(tuple(int(q[i]) for i in range(q.degree()+1)),p)) for q in (q5,q6))
            C=tuple((int(p5(t)),int(p6(t))) for t in ts)
        G=[[u,t*u%p,v,t*v%p] for t,(u,v) in zip(ts,C)]
        d=det(G,p)
        assert d
        norm=norm*d%p;n+=1
    assert n==30 and norm
    print(p,n,"fixed quartet/fifth choices; compensated primitive determinant product",norm)
