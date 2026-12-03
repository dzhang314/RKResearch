#!/usr/bin/env python3
"""Padded companion-compound proof of the actual five-earlier minors."""
from flint import nmod_mat
from itertools import combinations
from math import prod
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
from sys import argv,path
here=Path(__file__).resolve().parent
fixed_key="dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-four-earlier-exclusion"
line=next(s for s in (here/"PINNED.tsv").read_text().splitlines() if s.split("\t")[0]==fixed_key)
digest=line.split("\t")[1]
root=next(Path(r).resolve()/fixed_key for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
          if (Path(r)/fixed_key/"SHA256SUMS").is_file()
          and sha256((Path(r)/fixed_key/"SHA256SUMS").read_bytes()).hexdigest()==digest)
path.insert(0,str(root))
from fixed import Fixed, PRIMES

assert argv[1:] in ([], ["direct"])
direct=bool(argv[1:])
def coeff(a,k):return a[k] if k<len(a) else 0
for p in PRIMES:
    C=Fixed(p,direct)
    M=lambda l:nmod_mat(l,p)
    E=M([[int(i==j) for j in range(6)] for i in range(6)])
    O=0*E
    pairs=tuple(combinations(range(4),2))
    rows=tuple(combinations(range(3),2))
    def det(A):
        if not direct:return int(M(A).det())
        A=[r[:] for r in A]
        n=len(A);out=1
        for i in range(n):
            j=next((j for j in range(i,n) if A[j][i]%p),None)
            if j is None:return 0
            if j!=i:A[j],A[i]=A[i],A[j];out=-out
            v=A[i][i]%p
            out=out*v%p
            for j in range(i+1,n):
                f=A[j][i]*C.inv(v)%p
                if f:
                    for k in range(i+1,n):A[j][k]=(A[j][k]-f*A[i][k])%p
                    A[j][i]=0
        return out%p
    def res(a,b):
        blocks=[[O]*6 for _ in range(6)]
        for j in range(3):
            for k in range(4):
                blocks[j+k][j]=a[k]; blocks[j+k][j+3]=b[k]
        return det([[int(blocks[i//6][j//6][i%6,j%6]) for j in range(36)] for i in range(36)])
    products=[1]*3
    count=0
    for sigma in C.roots:
        ts,P,T,S,F=C.context(sigma)
        F=C.scale(F,C.inv(F[-1]))
        N=[[0]*4 for _ in range(4)]
        for i in range(3):N[i+1][i]=1
        for i in range(4):N[i][3]=-F[i]
        if direct:
            base=[[int(j==i) for j in range(4)] for i in range(4)]
            cols=[[N[j][i] for j in range(4)] for i in range(4)]
            wedge=lambda a,b:[a[i]*b[j]-a[j]*b[i] for i,j in pairs]
            s=[tuple(x+y for x,y in zip(wedge(cols[k],base[l]),wedge(base[k],cols[l]))) for k,l in pairs]
            q=[wedge(cols[k],cols[l]) for k,l in pairs]
            Sm,Qm=M([list(x) for x in zip(*s)]),M([list(x) for x in zip(*q)])
        else:
            Sm=M([[N[i][k]*(j==l)-N[j][k]*(i==l)+(i==k)*N[j][l]-(j==k)*N[i][l] for k,l in pairs] for i,j in pairs])
            Qm=M([[N[i][k]*N[j][l]-N[i][l]*N[j][k] for k,l in pairs] for i,j in pairs])
        assert Sm*Qm==Qm*Sm
        A1=F[3]*E+Sm
        A0=F[2]*E+Sm*A1-Qm
        At={z:z*z*E+z*A1+A0 for z in ts}
        Bt={z:z*z*E-z*Sm+Qm for z in ts}
        it={z:C.ip(C.card((0,*ts),z)) for z in ts}
        i2={z:C.ip(it[z]) for z in ts}
        for theta in ts:
            fs=tuple(t for t in ts if t!=theta)
            if direct:
                # Build the original two input columns at four allowed parameters.
                inputs=tuple(x for x in range(p) if x not in ts)[:4]
                samples=[]
                for xi in inputs:
                    original=[]
                    for h in (0,1):
                        w={t:(pow(t,h,p)*T[t]*C.inv(C.ev(F,t))*prod(e-xi for e in ts if e!=t)%p)*Bt[t] for t in ts}
                        output=[]
                        for j,ip in ((2,it),(3,it),(3,i2)):
                            vals=[]
                            for z in fs:
                                adv=sum((C.ev(ip[t],z)*w[t] for t in ts),O)
                                vals.append(C.inv(T[z])*(At[z]*adv))
                            # A fresh Vandermonde row for the output coefficient.
                            cv=[coeff(C.interp(fs,[int(z==u) for z in fs]),j) for u in fs]
                            output.append(sum((k*A for k,A in zip(cv,vals)),O))
                        original.append(output)
                    div=C.inv(prod(t-xi for t in ts))
                    samples.append([div*(original[0][i]*original[1][j]-original[0][j]*original[1][i]) for i,j in rows])
                cubic=[]
                for l in range(3):
                    cs=[]
                    for j in range(4):
                        lam=[coeff(C.interp(inputs,[int(t==z) for t in inputs]),j) for z in inputs]
                        cs.append(sum((c*s[l] for c,s in zip(lam,samples)),O))
                    cubic.append(cs)
            else:
                h={z:C.card(fs,z) for z in fs}
                v={t:[(T[t]*C.inv(C.ev(F,t))%p)*(Bt[t]*sum(
                            (coeff(h[z],j)*C.ev(ip[t],z)*C.inv(T[z])*At[z] for z in fs),O))
                      for j,ip in ((2,it),(3,it),(3,i2))] for t in ts}
                cubic=[]
                for k,l in rows:
                    m=[O]*4
                    for t,s in combinations(ts,2):
                        a=(s-t)*(v[t][k]*v[s][l]-v[t][l]*v[s][k])
                        const=C.scale(C.hull(tuple(e for e in ts if e not in (t,s))),-1)
                        for j in range(4):m[j]=m[j]+coeff(const,j)*a
                    cubic.append(m)
            ds=[res(cubic[i],cubic[j]) for i,j in rows]
            assert all(ds), (p,sigma,theta,ds)
            products=[u*v%p for u,v in zip(products,ds)]
            count+=1
    assert count==30
    print(f"{p}: {count} proper ordered pairs; three padded cubic-pair products {products}.")
