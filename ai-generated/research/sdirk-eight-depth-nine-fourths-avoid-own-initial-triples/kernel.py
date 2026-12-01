from pathlib import Path
import json,sys
from flint import nmod_poly as F
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts'));from stockpoly import kernel
jobs=[]
for x in json.loads((D/'controls.json').read_text()):
 for z in x['places']:
  p=z['p'];A=F(z['source'],p);b=F(z['w'],p);assert sum((z['ell']**i*F(t,p)for i,t in enumerate(z['rr'][1:])),F([],p))%A==b;jobs.append((p,z['source'],z['w']))
kernel(D,'SDIRK8DepthNineFourthsAvoidOwnTriples','allOccupiedFourthSeparators',jobs,'--emit'in sys.argv)
