"""Held-constructor order-10 trajectory comparison on the existing 21-case suite."""
import json,math,os,sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import gmpy2 as G
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk-accuracy-measures-high-order-trajectory"))
from tables import table,Q
from fractions import Fraction
from problems import specs,truth,cast,F
from trajectory import simulate,qtab,discrepancy
B=Path(__file__).resolve().parent
methods={m['name']:table([[str(Fraction(x.lower().replace('d','e'))) for x in row] for row in m['A']],[str(Fraction(x.lower().replace('d','e'))) for x in m['b']]) for m in json.loads((B/'methods.json').read_text())}
def run(i):
 s=dict(specs[i]);s['times']=[s['times'][0]]
 m=s['model'];T=Q(str(s['times'][0]))
 if m=='burgers':l0,k0,l1,k1=2,46,4,54
 elif m=='lorenz':l0,k0,l1,k1=2,46,4,54
 else:l0,k0,l1,k1=2,40,4,52
 ya=truth(s,200,l0,k0)[-1];yb=truth(s,264,l1,k1)[-1]
 with G.context(precision=264):
  sc=tuple(map(cast,s.get('scale',[1]*s['dim'])));x=tuple(map(cast,s['y0']))
  norm=lambda a,b:float(discrepancy(a,b,sc))
  rd=norm(ya,yb)
 rows=[]
 for name,tab in methods.items():
  active=1+max(i for i,b in enumerate(tab[1]) if b)
  assert active==len(tab[1])
  for work in (0,4080,8160):
   N=32 if work==0 else work//active
   assert work==0 or N*active==work
   h=T/N
   Y,_,fail=simulate(tab,s,h,N,192,x)
   if fail:rows.append(dict(name=name,N=N,work=N*active,mode=work,fail=fail));continue
   with G.context(precision=264):er=norm(Y[-1],yb)
   row=dict(name=name,N=N,work=N*active,mode=work,high=er)
   for q in (24,53):
    st=qtab(tab,q)
    Z,_,f1=simulate(st,s,h,N,192,x)
    W,_,f2=simulate(st,s,h,N,q,x)
    if f1 or f2:row[str(q)]=dict(fail=[f1,f2]);continue
    with G.context(precision=264):
     row[str(q)]=dict(total=norm(W[-1],yb),storage=norm(Z[-1],Y[-1]),arithmetic=norm(W[-1],Z[-1]))
   rows.append(row)
 out=dict(key=s['key'],model=m,domain=s['domain'],T=float(T),refdiff=rd,rows=rows)
 (B/'cases').mkdir(exist_ok=True)
 (B/'cases'/f'{i:02d}.json').write_text(json.dumps(out,indent=2)+'\n')
 return s['key'],rd
if __name__=='__main__':
 with ProcessPoolExecutor(max_workers=4) as pool:
  for result in pool.map(run,range(len(specs))):print(result,flush=True)
