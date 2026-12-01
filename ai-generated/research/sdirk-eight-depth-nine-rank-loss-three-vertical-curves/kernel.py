"""Emit/check all six original finite-place Bezout separators by lossless packed integer identities."""
from pathlib import Path
import sys,json
from flint import nmod_poly as F
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts'));from stockpoly import kernel
j=[]
for a in json.loads((D/'controls.json').read_text()):
 for s in a['places']:
  p=s['p'];f=F(s['source'],p);r=[F(t,p)for t in s['rr']];lhs=sum((s['ell']**i*t for i,t in enumerate(r[1:])),F([],p)) %f;assert lhs==F(s['sep'],p);j.append((p,s['source'],s['sep']))
kernel(D,'SDIRK8DepthNineRankLossVerticalCurves','allStrictVerticalSeparators',j,'--emit'in sys.argv)
