#!/usr/bin/env python3
import json
from pathlib import Path
from itertools import combinations,product
from math import comb,factorial
from flint import nmod_mat,nmod_poly
SUB=list(combinations(range(7),4))
IDX={xs:k for k,xs in enumerate(SUB)}
TERMS=[]
for j,J in enumerate(SUB):
    opts=[]
    for k in J:
        opts.append([(k,1,1,-1),(k+1,0,-1,-1)] if k<6 else
                    [(6,1,1,-1)]+[(q,0,1,q) for q in range(7)])
    for ts in product(*opts):
        rows=[t[0] for t in ts]
        if len(set(rows))<4: continue
        s=(-1)**sum(a>b for k,a in enumerate(rows) for b in rows[k+1:])
        for t in ts: s*=t[2]
        assert s in [-1,1]
        k=sum(t[1] for t in ts)
        ci=max(t[3] for t in ts)
        TERMS.append((IDX[tuple(sorted(rows))]*35+j,k,ci,s))

def jacobi(n,p):
    l=[(-1)**(n-j)*comb(n,j)*factorial(n+1+j)//factorial(1+j) for j in range(n+1)]
    L=pow(l[-1]%p,-1,p)
    return nmod_poly([((-1)**(n+k)*sum(v*comb(j,k) for j,v in enumerate(l) if j>=k)*L)%p for k in range(n+1)],p)

def interpolate(samples,p):
    F=nmod_poly([],p); G=nmod_poly([1],p)
    X=nmod_poly([0,1],p)
    for u,v in samples:
        F+=G*((v-int(F(u)))*pow(int(G(u)),-1,p)%p)
        G*=X-u
    return F

def sample(p,a6,a7,u):
    h=int(a6(u))
    if u in [0,1] or not h: return
    S=(a7-a6*(int(a7(u))*pow(h,-1,p)%p))
    X=nmod_poly([0,1],p)
    T,Srem=divmod(S,X-u)
    assert Srem.is_zero()
    R=T*(X-1)
    coeff=[int(R[i]) for i in range(7)]
    vals=[[((420//(k+e+1))*pow(u,k,p))%p for k in range(5)] for e in [0,1]]
    mats=[[0]*1225 for _ in [0,1]]
    for ij,k,r,s in TERMS:
        a=(s if r<0 else s*coeff[r])
        mats[0][ij]+=a*vals[0][k]
        mats[1][ij]+=a*vals[1][k]
    scale=pow(h,20,p)
    return [int(nmod_mat(35,35,[v%p for v in M],p).det())*scale%p for M in mats]

def main():
    result=[]
    for p in (1009,1013,1019):
        j6=jacobi(6,p); j7=jacobi(7,p)
        tables=[[],[]]
        for u in range(1,p):
            val=sample(p,j6,j7,u)
            if val is not None:
                for i in [0,1]: tables[i].append((u,val[i]))
            if len(tables[0])>=267: break
        N=[interpolate(M[:261],p) for M in tables]
        for i in [0,1]:
            assert N[i].degree()==260
            assert int(N[i][260])==pow(420//(5+i),35,p)
            for x,y in tables[i][261:]: assert int(N[i](x))==y
        G,U,V=N[0].xgcd(N[1])
        assert G.is_one()
        assert U*N[0]+V*N[1]==G
        print('prime',p,'two exact degrees',*(f.degree() for f in N),
              'first cleared leading coefficients',*(int(f[260]) for f in N),
              'gcd',str(G),'extra interpolation checks',len(tables[0])-261,flush=True)
        result.append({'prime':p,'F':[int(t) for t in N[0].coeffs()],
                       'G':[int(t) for t in N[1].coeffs()],
                       'U':[int(t) for t in U.coeffs()],
                       'V':[int(t) for t in V.coeffs()]})
    Path('moving_norm_receipt.json').write_text(
        json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')

if __name__=='__main__': main()
