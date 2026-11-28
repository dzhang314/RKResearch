#!/usr/bin/env python3
"""A stable two-tier finite witness excluding every conjugate of a residue u."""
from check_other_star_rank import primitive,modulo,prim
from arithmetic_fast import deg
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,nmod_poly
from sympy import primerange
from functools import reduce

def eval_h(data,p,h0):
    W={};powH=[pow(h0,i,p) for i in range(max((i for i,j,k in data),default=-1)+1)]
    for (i,j,k),c in data.items():
        W[j,k]=(W.get((j,k),0)+c*powH[i])%p
    return {k:v for k,v in W.items() if v}
def eval_u(data,K,x,P):
    L=[K.zero()]*(max((j for j,k in data),default=-1)+1)
    U=[K.one()]
    for i in range(max((k for j,k in data),default=-1)):U.append(U[-1]*x)
    for (j,k),v in data.items():L[j]+=v*U[k]
    return P(L)
def no_d_place(f,rows,inner,limit=700,scout=False):
    Pr=[prim(q) for q in rows];raw=[(k,primitive(q),deg(q)[1]) for k,q in inner]
    seen=0
    for p in map(int,primerange(11,limit)):
        try:Q=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in f.coeffs()],p)
        except ValueError:continue
        if Q.degree()!=f.degree():continue
        for h0,e in Q.roots():
            if e!=1:continue
            h0=int(h0)
            prow=[modulo(A,p,h0) for A in Pr]
            if not any(R.degree()==deg(q)[1] for R,q in zip(prow,rows)):continue
            g=reduce(lambda r,s:r.gcd(s),prow)
            if g.degree()==0:return ('no u',p,h0)
            if g.degree()>10:continue # optional search cutoff, never accepted as a theorem
            Ks=fmpz_mod_poly_ctx(p)
            DP=[(k,eval_h(A,p,h0),d) for k,A,d in raw]
            summary=[];ok=True
            for U,i in g.factor()[1]:
                K=fq_default_ctx(modulus=Ks(list(map(int,U.coeffs()))),var='u');P=fq_default_poly_ctx(K);x=K.gen()
                r=[(k,eval_u(A,K,x,P),d) for k,A,d in DP]
                stable=[k for k,v,d in r if v.degree()==d]
                if not stable:ok=False;summary.append((str(U),'unstable d'));continue
                z=reduce(lambda t,q:t.gcd(q),[v for k,v,d in r])
                if not z.is_one():ok=False
                summary.append((str(U),z.degree(),str(z)[:100],stable))
            if ok:return ('no d over any u root',p,h0,summary)
            if scout and seen<5:
                print('unclosed residue',p,h0,str(g),summary,flush=True)
                seen+=1
    return None
