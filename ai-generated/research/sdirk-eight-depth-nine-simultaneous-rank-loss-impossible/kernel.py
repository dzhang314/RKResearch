from pathlib import Path
import json,sys
from flint import nmod_poly as F
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts'));from stockpoly import kernel
jobs=[]
for r in json.loads((D/'controls.json').read_text()):
 p=r['p'];f=F(r['strict'],p);w=sum((r['ell']**i*F(t,p)for i,t in enumerate(r['rr'][1:])),F([],p))%f;assert w==F(r['sep'],p);jobs.append((p,r['strict'],r['sep']))
kernel(D,'SDIRK8DepthNineNoDoubleRankLoss','allSimultaneousRankSeparators',jobs,'--emit'in sys.argv)
