"""Outward nonzero resultants on the four exact dense-six forward banks."""
from pathlib import Path
from hashlib import sha256
from itertools import permutations
from math import prod
import os,sys
from flint import arb_poly,arb_mat

here=Path(__file__).resolve().parent
base=here.parent/"erk12-f11-dense-six-five-eval-actuation-order10"
if not base.exists():
    base=Path(os.environ["RK_RESEARCH_DIR"])/base.name
assert sha256((base/"construction.py").read_bytes()).hexdigest()==(here/"anchor.sha256").read_text().strip()
sys.path.insert(0,str(base))
from construction import (md,sp,head,arb,Z,O,q,fmpq_poly,to_rat,prod_poly,
                          graft,rank_lower,size,density,prim,ev,dot,checkzero)

def tighten_other_head():
    ca,cb=map(md.rat,md.ival[0][0])
    p=fmpq_poly([md.rat(c)for c in reversed(sp.Poly(md.f,md.T).all_coeffs())])
    positive=p(ca)>0
    assert p(ca)*p(cb)<0
    for _ in range(650):
        z=(ca+cb)/2
        if (p(z)>0)==positive:ca=z
        else:cb=z
    md.ival[0]=((to_rat(ca),to_rat(cb)),1)
    assert p(ca)*p(cb)<0 and cb-ca<q("1/"+"1"+"0"*325)

def det_poly(M):
    r=arb_poly()
    for p in permutations(range(4)):
        s=(-1)**sum(p[i]>p[j]for j in range(4)for i in range(j))
        r+=s*prod((M[i][j]for i,j in enumerate(p)),start=arb_poly([1]))
    return r

def moment_det(roots,mark):
    # X prod(X-rho r) times 1, X, or X-1; coefficients are polynomials in rho.
    rows=[[arb_poly([0]),arb_poly([1])]]
    if mark==1:rows.append([arb_poly([0]),arb_poly([1])])
    if mark==-1:rows.append([arb_poly([-1]),arb_poly([1])])
    rows.extend([arb_poly([0,-a]),arb_poly([1])]for a in roots)
    poly=prod_poly(rows)
    mom=[sum((v*(O/(i+j+1))for j,v in enumerate(poly)),arb_poly())for i in range(7)]
    p=det_poly([[mom[i+j]for j in range(4)]for i in range(4)])
    assert p.degree()==12 and 0 not in p[12]
    return p*(O/p[12])

def resultant(p,q):
    n,m=p.degree(),q.degree()
    rows=[]
    for f,k in ((p,m),(q,n)):
        a=list(reversed(f.coeffs()))
        rows.extend([Z]*i+a+[Z]*(k-i-1)for i in range(k))
    r=arb_mat(rows).det()
    assert 0 not in r
    return "+" if r>0 else "-"

def old_source_ranks(A,D,c):
    from functools import lru_cache
    @lru_cache(None)
    def p(t):
        ch=list(map(p,t))
        return [prod((dot(row,v)for v in ch),start=O)for row in A]
    T=graft(7)
    assert rank_lower([p(t)for L in T[1:7]for t in L])==11
    E=[c[j]for j in (0,7,8,9,10)]
    HH=[]
    for t in T[7]:
        if any(size(u)>5 for u in t):continue
        h=[-dot(row,p(t))for row in D]+[O*7/density(t)]
        for a in E:checkzero(ev(h,a))
        HH.append(h)
    assert rank_lower(HH)==2
    R=[[prim(list(col),c[i])-v for col,v in zip(zip(*D),A[i]+[Z]*(11-i),strict=True)]
       for i in (7,8)]
    assert rank_lower([[dot(r,p(t))for r in R]for t in T[6]])==2

def run():
    tighten_other_head()
    cases=[(0,-1),(0,1),(1,-1),(1,1)]
    first=[("+","-"),("+","-"),("+","+"),("-","+")]
    marked=["+","+","-","+"]
    for k,(i,s) in enumerate(cases):
        A,D,c=head(i,s)
        old_source_ranks(A,D,c)
        roots=[[c[j],c[9],c[10]]for j in (8,7)] # Omit the current bad contact.
        P=[moment_det(v,0)for v in roots]
        Q=[moment_det(v,1)for v in roots]
        H=[moment_det(v,-1)for v in roots]
        j=tuple(resultant(u,v)for u,v in zip(P,Q,strict=True))
        m=resultant(*H)
        assert j==first[k] and m==marked[k]
        print(f"head {i},{s}: old literal ranks 11/2/2; degree-12 first resultants {j}; marked {m}")
    print("all eight first-primitive and four two-contact marked resultants exclude zero")

if __name__=="__main__":
    run()
