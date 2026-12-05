"""Reuse the shared high-precision atlas engine. All paths remain explicit."""
import argparse,sys,multiprocessing
from pathlib import Path
from earth_atlas import S
p=argparse.ArgumentParser();p.add_argument('--atlas-dir',type=Path,required=True);p.add_argument('--tables-dir',type=Path,required=True);p.add_argument('--out-dir',type=Path,required=True);p.add_argument('--jobs',type=int,default=2);args=p.parse_args()
sys.path[:0]=[str(args.atlas_dir.resolve()),str(args.tables_dir.resolve())]
import local
from jet import J
local.BASE=args.out_dir.resolve();local.BASE.mkdir(exist_ok=True,parents=True);local.S=S
old=local.compile_model
def guarded(s):
    f=old(s);i=s['id']
    def run(t,y):
        vals=tuple(a.a[0] if isinstance(a,J) else a for a in y)
        if i=='stommel-thermohaline':assert vals[1]>2*vals[0]
        if i=='eisenman-arctic-ice':
            ice,=vals;tt=t.a[0] if isinstance(t,J) else t
            import math
            assert ice<0 and (1+.43*math.tanh(float(ice)*12.5))*(1-1.5*math.cos(2*math.pi*float(tt)))-1.2-.73*math.cos(2*math.pi*(float(tt)-.15))<0
        if i=='daisyworld':
            black,white=map(float,vals);alb=.5-.25*black+.25*white;temp=(917*(1-alb)/5.67e-8)**.25-273
            assert black+white<1 and all(abs(22.5-temp-20*(alb-v))<(1/.003265)**.5 for v in (.25,.75))
        if i=='richards-vertical-column':assert all(0<a<1 for a in vals)
        if i=='roering-hillslope':assert max(abs(z-w) for z,w in zip((0,)+vals,vals+(0,)))<1
        if i=='rate-state-fault':assert min(vals)>0
        if i=='stream-power-incision':assert min(vals[0],vals[1])>vals[2]>vals[3]>0
        return f(t,y)
    return run
local.compile_model=guarded
if __name__=='__main__':
    with multiprocessing.get_context('fork').Pool(args.jobs) as pool:
        for i in pool.imap_unordered(local.run,range(len(S))):print(*i,flush=True)
