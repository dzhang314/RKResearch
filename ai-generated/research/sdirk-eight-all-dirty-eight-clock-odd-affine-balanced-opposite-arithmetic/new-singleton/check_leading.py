#!/usr/bin/env python3
"""Exclude a leading loss of the genuine fourth singleton clock quadratic."""
from check_small_charts import *
pa=strip(cvar(FO,2,2),(*base,HD))
assert deg(pa)==(5,6,0) and [(deg(q),e) for q,e in pa.factor()[1]]==[((5,6,0),1)]
hguard=[q for q in base if deg(q)[1]==0]
rr=hpoly(strip(pa.resultant(FL,'u'),hguard))
assert rr.degree()==286 and sorted((q.degree(),e) for q,e in rr.factor()[1])==[(3,1),(12,1),(109,1),(162,1)]
for f,e in rr.factor()[1]:
    n=f.degree()
    if n in (109,162):
        p,h0,u0={109:(19,2,5),162:(17,7,4)}[n]
        good_place(f,p,h0,u0,FL,pa,[*rear_regular,*rear_nodal])
        continue
    hs=symbols('h')
    K=QQ.alg_field_from_poly(Poly(sum(hs**i*QQ.to_sympy(QQ.convert(f[i]))
        for i in range(len(f))),hs,domain=QQ))
    UR,vv=ring('vv',K); eta=K.unit
    def exu(P):
        out={}
        for (i,j,k),c1 in P.to_dict().items():
            assert not k
            out[j,]=out.get((j,),K.zero)+K.convert(QQ.convert(c1))*eta**int(i)
        return UR.from_dict({i:c for i,c in out.items() if c})
    uu=exu(FL).gcd(exu(pa))
    assert uu.degree()==1 and uu.gcd(exu(base[8])).degree()==1
    print('degree-drop exact h fibre',n,'forces C(u)=0',flush=True)
print('genuine fourth singleton clock gate has full quadratic degree')
