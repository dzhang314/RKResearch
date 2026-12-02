#!/usr/bin/env python3
"""Fixed r=6 primitive fits for the cubic and quadratic forward cofactors."""
import ast
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
here=Path(__file__).resolve().parent
name="dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit"
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
srcdir=next(r/name for r in roots if (r/name/"SHA256SUMS").exists() and
            sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
src=ast.parse((srcdir/"gate.py").read_text())
assert isinstance(src.body[-1],ast.For)
src.body=src.body[:-1]
exec(compile(src,str(srcdir/"gate.py"),"exec"))

pairs=tuple(combinations(range(4),2))

def mat(n,a):
    return tuple(tuple(a(i,j) for j in range(n)) for i in range(n))

def mplus(A,B):
    return mat(len(A),lambda i,j:norm(A[i][j]+B[i][j]))

def mscale(x,A):
    return mat(len(A),lambda i,j:norm(x*A[i][j]))

def mmul(A,B):
    n=len(A)
    return mat(n,lambda i,j:norm(sum(A[i][k]*B[k][j] for k in range(n))))

def msum(lst,n):
    a=mat(n,lambda i,j:0)
    for z in lst: a=mplus(a,z)
    return a

def compounds(F):
    C=mat(4,lambda i,j:int(i==j+1) if j<3 else -scale(F[i],F[4]))
    if direct:
        cols=tuple(zip(*C))
        U=mat(4,lambda i,j:int(i==j))
        def wedge(a,b):
            return tuple(a[i]*b[j]-a[j]*b[i] for i,j in pairs)
        S=tuple(zip(*(tuple(a+b for a,b in
                  zip(wedge(cols[k],U[l]),wedge(U[k],cols[l]))) for k,l in pairs)))
        Q=tuple(zip(*(wedge(cols[k],cols[l]) for k,l in pairs)))
    else:
        S=tuple(tuple(norm(C[i][k]*(j==l)-C[j][k]*(i==l)
                        +(i==k)*C[j][l]-(j==k)*C[i][l])
                      for k,l in pairs) for i,j in pairs)
        Q=tuple(tuple(norm(C[i][k]*C[j][l]-C[i][l]*C[j][k])
                      for k,l in pairs) for i,j in pairs)
    return S,Q

for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%x for x in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if at(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*x) for x in hull(roots))==tuple(x%p for x in D)
    grid=(0,1)+roots
    beta={t:primitive(cardinal(grid,t),1) for t in grid}
    vals=[[],[],[]]
    for rho in roots:
        R=tuple(t for t in roots if t!=rho)
        f=hull(R)
        x_f=(0,)+f
        yf=tuple(a-b for a,b in zip(f+(0,),x_f))
        T={t:primitive(x_f,t) for t in R+(rho,)}
        assert all(red(v) for v in T.values())
        S={t:primitive(yf,1)-primitive(yf,t) for t in R}
        F=interp(R,tuple(norm(-beta[t]*prod(t-s for s in R if t!=s)*T[t]*S[t])
                         for t in R))
        assert red(F[4]) and all(red(at(F,t)) for t in R)
        # Cubic forward cofactor, with actual affine complement x-eta.
        P0=interp((0,rho)+R,(0,0)+tuple(scale(t*T[t],at(F,t)) for t in R))
        P1=interp((0,rho)+R,(0,0)+tuple(scale(-T[t],at(F,t)) for t in R))
        V=[]
        for t in R:
            if direct:
                a=[F[j+1] for j in range(4)]
                # Exact synthetic division, descending in the formal parameter.
                for j in range(2,-1,-1): a[j]+=t*a[j+1]
            else:
                a=[sum(F[k]*t**(k-1-j) for k in range(j+1,5))%p
                   for j in range(4)]
            V.append(mul(tuple(a),(scale(primitive(P0,t),T[t]),
                                   scale(primitive(P1,t),T[t]))))
        g=tuple(interp(R,tuple(v[j] for v in V))[4] for j in range(5))
        v=quotient_norm(F,g)
        assert v
        vals[0].append(v)

        # Two root positions use additive and multiplicative compounds.
        Cadd,Cmul=compounds(F)
        one=mat(6,lambda i,j:int(i==j))
        sqminus=mplus(mmul(Cadd,Cadd),mscale(-1,Cmul))
        A={t:msum((mscale(t*t,one),mscale(-t,Cadd),Cmul),6) for t in R}
        B={t:msum((mscale(F[4]*t*t+F[3]*t+F[2],one),
                       mscale(F[4]*t+F[3],Cadd),mscale(F[4],sqminus)),6)
           for t in R}
        if direct:
            # Fully interpolate the matrix-valued scalar profile on all
            # seven anchored sites before taking its primitive.
            P=tuple(tuple(interp((0,rho)+R,(0,0)+tuple(
                   scale(B[t][i][j]*T[t],at(F,t)) for t in R)) for j in range(6))
                   for i in range(6))
            read={t:mmul(A[t],mat(6,lambda i,j:scale(primitive(P[i][j],t),T[t])))
                  for t in R}
        else:
            D6={s:cardinal((0,rho)+R,s) for s in R}
            read={t:mmul(A[t],msum((mscale(scale(primitive(D6[s],t)*T[s],
                                                          T[t]*at(F,s)),B[s])
                                        for s in R),6)) for t in R}
        for k in (3,4):
            if direct:
                G=mat(6,lambda i,j:interp(R,tuple(read[t][i][j] for t in R))[k])
            else:
                G=msum((mscale(cardinal(R,t)[k],read[t]) for t in R),6)
            z=det(G)
            assert z
            vals[k-2].append(z)
    assert [len(a) for a in vals]==[6,6,6]
    print(p,"grade-six cubic norm / quadratic third and fourth compound norms",
          *(prod(a)%p for a in vals))
