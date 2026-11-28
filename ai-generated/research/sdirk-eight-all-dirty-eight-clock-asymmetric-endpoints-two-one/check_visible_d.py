#!/usr/bin/env python3
"""Replay oriented D/S (2,1) where the rear sees the other doubled clock."""
from low_degree_fibres import *
from check_visible_a import proved

expected={
 ('A2','A2'):[(2,1),(6,1),(8,2),(16,1),(30,2),(58,1)],
 ('A2','A3'):[(4,1),(4,1),(6,1),(8,2),(12,1),(16,1),(34,1),(44,1)],
 ('A2','S'):[(8,2),(16,1),(34,1),(48,1)],
 ('A3','A2'):[(2,1),(3,1),(4,1),(4,1),(6,1),(8,2),(12,1),(16,1),(44,1),(52,1)],
 ('A3','A3'):[(2,1),(2,1),(3,1),(4,1),(6,1),(8,2),(12,2),(16,1),(18,2),(27,1)],
 ('A3','S'):[(1,1),(2,1),(2,1),(8,2),(12,1),(16,1),(33,1),(36,1)],
 ('S','A2'):[(6,1),(8,2),(9,2),(48,1),(66,1)],
 ('S','A3'):[(6,1),(8,2),(9,2),(12,1),(36,1),(39,1)],
 ('S','S'):[(2,1),(4,1),(8,2),(8,4),(9,2),(35,1)],
}

def cap(f,eq):
    # Only a scheduling optimization: every returned certificate separately
    # repeats primality, simple-place and actual degree checks.
    rows=list(map(prim,eq));best=None
    for pp in primerange(11,401):
        p=int(pp)
        try:r=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in f.coeffs()],p)
        except ValueError:continue
        if r.degree()!=f.degree():continue
        for h0,e in r.roots():
            if e!=1:continue
            G=[modulo(P,p,int(h0)) for P in rows]
            if not any(q.degree()==deg(t)[1] for q,t in zip(G,eq)):continue
            g=reduce(lambda a,b:a.gcd(b),G)
            if not g:continue
            if best is None or g.degree()<best:best=g.degree()
        if best is not None and best<=1:break
    return best

def finish(f,eq,gu):
    degree=cap(f,eq)
    if degree is not None and degree>1:
        r=low_degree_certificate(f,eq,gu,degree)
        if r[0]=='low-degree exact guard support':return r
    return certificate(f,eq,gu)

def run():
    for lf,lr in product(('A2','A3','S'),repeat=2):
        R=setup(lf,lr,'d');assert R is not None
        eq,gu,gh,_=R
        H=h_projection(eq,gh)
        assert sorted((f.degree(),e) for f,e in H.factor()[1])==expected[lf,lr]
        print('visible-other-D roles',lf,lr,'h degree',H.degree(),flush=True)
        for f,e in H.factor()[1]:
            ans=finish(f,[Q for _,Q in eq],gu)
            assert ans[0] in proved|{'low-degree exact guard support'},(lf,lr,f,ans)
            print(' exact h factor degree',f.degree(),'multiplicity',e,ans,flush=True)
    print('all nine (2,1) role pairs with visible rear D other than the front endpoint excluded')
if __name__=='__main__':run()
