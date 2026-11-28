#!/usr/bin/env python3
"""Validate the nine exact (2,1) phases where the rear sees the front endpoint D."""
from phase_core import *
proved={'constant residue gcd','exact h-only true guard','exact guard identically zero',
        'linear true guard remainder','subresultant exact forbidden line',
        'exact small guard gcd degree1','direct exact coefficient gcd'}
expected={('A2','A2'):[(46,1)],('A2','A3'):[(2,1),(4,1),(25,1)],('A2','S'):[(31,1)],
          ('A3','A2'):[(3,1),(4,1),(8,1),(12,1),(24,1),(39,1),(46,1)],
          ('A3','A3'):[(2,1),(4,1),(12,1),(12,1),(18,1),(24,1),(25,1)],
          ('A3','S'):[(3,1),(4,1),(5,1),(12,1),(24,1),(31,1),(33,1)],
          ('S','A2'):[],('S','A3'):[(1,2),(2,2),(15,2)],('S','S'):[]}

def run():
    for lf,lr in product(('A2','A3','S'),repeat=2):
        q=setup(lf,lr,'a');assert q is not None
        eq,gu,gh,_=q
        H=h_projection(eq,gh)
        assert sorted((p.degree(),e) for p,e in H.factor()[1])==expected[lf,lr]
        print('exact roles',lf,lr,'guarded h degree',H.degree(),flush=True)
        for f,k in H.factor()[1]:
            ans=certificate(f,[p for i,p in eq],gu);assert ans[0] in proved,(lf,lr,f,ans)
            print('  h field degree',f.degree(),'multiplicity',k,ans,flush=True)
    print('both-D front, one-D rear seeing physical front endpoint: all nine true role pairs excluded')
if __name__=='__main__':run()
