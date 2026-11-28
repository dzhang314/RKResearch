#!/usr/bin/env python3
"""A rational 17-stage lattice witness from the earlier paid seven-body profile."""
from runpy import run_path
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations,permutations,product
from affine import poly,I,val,dot,rref,pay_affine,paid
import argparse,json

W=Path(__file__).resolve().parent
L=run_path(str(W/'local-late-zero.py'))
Z,M,C=L['Z'],L['M'],L['C']
red,mod_options,rep=L['red'],L['mod_options'],L['rep']
P=17
E=tuple(map(Q,('3/10','8/15','2/5','2/15')))
B=tuple(sorted((*C,*E)))
rho=Q(100,7)
D,H=M['offset'](B)
assert len({0,1,*[red(x,P) for x in B]})==9 and all(map(paid,D.values())) and all(D.values())
slots,A,t=M['body_sys'](C,E,rho,D,H)
sol=rref(A,t);assert sol is not None
q,why=pay_affine(*sol);assert q is not None and all(map(paid,q))
print('actual paid full body',E,rho,why,flush=True)
R=mod_options(P,B,rho,E,D,None)
print('separated strong-weight head options mod17',R,flush=True)

def ready():
    for s in R:
        for x,y,z in permutations(s):
            for a,b in product(rep(x,P)[:4],rep(y,P)[:4]):
                w=rho-1/a-1/b
                if not w:continue
                c=1/w
                assert red(c,P)==z
                body=(a,b,c);xs=tuple(1-t for t in body)
                t0={0,1,*B,*xs}
                assert len(t0)==12
                Wt={u:I(f:=poly(t0-{u}),0)/val(f,u) for u in t0}
                assert all(v.denominator%P!=0 for v in Wt.values())
                assert all(red(Wt[u],P) for u in (1,*xs))
                a,b,K,d,g=Z['reverse_full'](E,rho,D,q,slots,body,Wt)
                X=dict(local_primes=[17],uncopied_body=list(map(str,E)),
                       body=list(map(str,B)),rho=str(rho),heads=list(map(str,body)))
                F,H=Z['fold'](a,b,K,d,g,Wt[0],json.loads((W/'boole-target-old.json').read_text()),None,X)
                if F['common_denominator']%17==0:continue
                x=[red(Q(F['scaled_next_'+p]),17) for p in ('bush','tall','mixed')]
                if not any(x):continue
                F['unit_defects_by_prime']={'17':x}
                return F,H
    return None

p=argparse.ArgumentParser();p.add_argument('out',type=Path);a=p.parse_args()
R0=ready();assert R0
F,H=R0
a.out.write_text(json.dumps(F,separators=(',',':'))+'\n')
a.out.with_name(a.out.stem+'-reverse.json').write_text(json.dumps(H,separators=(',',':'))+'\n')
print({k:v for k,v in F.items() if k not in ('A','b','c')},flush=True)
