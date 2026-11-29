"""Audit the ten degree-one completions of the exact tied D360 branch."""
import contextlib
import io
import json
from math import factorial, prod
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'dirk11-thirteen-k3-algebraic-tower'
PROJ=HERE.parent/'dirk11-thirteen-weighted-first-two-ghost-degree360'
BUILDER=HERE.parent/'dirk11-thirteen-f331-k3/build.py'
sys.path.insert(0,str(BASE))
from extract import exact_factorization, proper, marks, quartic, horner
from lift_tower import tower
fac=exact_factorization()
print("p | z,a,p0,r,s,t | cofactor pivots | inverse calls,product | d2,tall,bush")
for seed in json.loads((BASE/'scalars.json').read_text()):
    p=seed['prime'];z=seed['z']%p
    proc=subprocess.run([sys.executable,'-B',str(PROJ/'check-regular.py'),
            str(PROJ/'physical.txt'),'--factor','360','--place',str(p),str(-z%p),'1',
            '--clock-field-audit'], stdout=subprocess.PIPE,text=True,check=True)
    rec=next(json.loads(r[len('CLOCK_FIELD '):]) for r in proc.stdout.splitlines()
             if r.startswith('CLOCK_FIELD '))
    params=[seed[k]%p for k in ('a','p0','r','s','tau')]
    assert rec['prime']==p and rec['z']==z and rec['params']==params
    piv=rec['cofactors']; assert len(piv)==3 and all(v%p for v in piv)
    seed=seed|{'eta':1}
    low=tower(p,1,seed,fac) # tests every triangular root derivative, including old and Radau
    old=low['old']
    assert len(set(old+[low['a']]))==4 and low['x']!=low['y']
    assert rec['S']==[(-prod(old))%p,sum(old[i]*old[j] for i in range(3) for j in range(i))%p,(-sum(old))%p,1]
    # Execute the real square-solves builder over F_p, not a reproduction
    # of its expression list. Record and check each scalar inverse; its
    # own small polynomial inverses are also multiplied back and checked.
    inv=[]
    def tracked(*args):
        if len(args)==3 and args[1]==-1:
            a,m=int(args[0]),int(args[2]); assert m==p and a%p
            v=pow(a,-1,p); assert a*v%p==1
            inv.append(a%p); return v
        return pow(*args)
    with TemporaryDirectory() as temp:
        td=Path(temp); conf=td/'seed.json'; lit=td/'t.json'; conf.write_text(json.dumps(low))
        oldargv=sys.argv
        sys.argv=[str(BUILDER),'--ring-data',str(conf),'--output',str(lit)]
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                runpy.run_path(str(BUILDER),init_globals={'pow':tracked},run_name='__main__')
        finally: sys.argv=oldargv
        data=json.loads(lit.read_text())
    assert len(inv)>100 and prod(inv)%p
    top=json.loads((BASE/'literals'/('p331-e256-tied.json' if p==331 else f'p{p}-e256.json')).read_text())
    A,b,c=(data[k] for k in ('A','b','c'))
    assert c==[sum(row)%p for row in A] and c[1]==c[4]
    assert A==[[v%p for v in row] for row in top['A']]
    assert all([v%p for v in top[k]]==data[k] for k in ('b','c'))
    v=[1]*13
    for _ in range(11):v=[sum(a*x for a,x in zip(row,v))%p for row in A]
    tall=(factorial(12)*sum(w*s for w,s in zip(b,v))-1)%p
    bush=(12*sum(w*pow(t,11,p) for w,t in zip(b,c))-1)%p
    assert tall and A[0][0]==0 and A[1][1] and all(not any(row[i+1:]) for i,row in enumerate(A))
    print(f"{p} | {','.join(map(str,[z,*params]))} | {','.join(map(str,piv))} | "
          f"{len(inv)},{prod(inv)%p} | {A[1][1]},{tall},{bush}",flush=True)
