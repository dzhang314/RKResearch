#!/usr/bin/env python3
"""Reflected quadratic defect fit has drop v=1,2; actual first end unrestricted."""
from arithmetic_fast import setup,deg,strip
from rear_star_rankloss import C2,res,hd,fast_kernel
from check_other_star_rank import certificate,proved
from itertools import combinations
from pathlib import Path
from os import environ
from sys import argv
H,U=C2.gens()
if __name__=='__main__':
    file=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    kernel=fast_kernel(file) if file.is_file() else None
    for role in argv[1:] or ('A2','A3'):
        E,raw,F=setup(role,True,False,True);k=int(role[-1])-1
        for v in (1,2):
            f=lambda P:P.compose(H,H-k*v,U,ctx=C2)
            gu=[f(P) for P in raw+(F,)]+[U-1,U-2,U-v,U+v,U-2*v,U+2*v,2*U-v,2*U+v]
            # Same and opposite second residuals are excluded in the actual chart.
            kap=lambda a:1+2*a-a*a
            gu.extend((kap(U)-kap(v),kap(U)+kap(v)))
            assert all(gu)
            results=[(tag,strip(z,gu)) for tag,P in E if (z:=f(P))]
            eh=[p for p in gu if not deg(p)[1]]
            rows=dict(results);g=None
            tags=[('G',j) for j in ('012','Z','01','P','123','03') if j in rows]
            tags+=list(combinations(rows,2))
            used=set()
            print('literal low reflected fit',role,v,[(tag,deg(z)) for tag,z in results],flush=True)
            for a,b in tags:
                if frozenset((a,b)) in used:continue
                used.add(frozenset((a,b)))
                P,Q=rows[a],rows[b]
                if deg(P.gcd(Q))[1]>0:continue
                if r:=res(P,Q,kernel):
                    h=hd(strip(r,eh));g=h if g is None else g.gcd(h)
                    print(' projection h',a,b,h.degree(),g.degree(),flush=True)
                    if g.degree()<=70:break
            assert g is not None
            fs=g.factor()[1]
            n={('A2',1):18,('A2',2):14,('A3',1):18,('A3',2):15}[role,v]
            assert g.degree()==n and [(p.degree(),e) for p,e in fs]==[(n,1)]
            print(' h support',g.degree(),[(p.degree(),e) for p,e in fs],flush=True)
            for p,e in fs:
                ans=certificate(p,list(rows.values()),gu)
                print(' h fibre',p.degree(),e,ans,flush=True)
                assert ans[0] in proved
