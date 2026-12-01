from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts'));from stockpoly import kernel
ds=json.loads((D/'controls.json').read_text());jobs=[(v['p'],v['f'],v[w])for b in ds for v in b['sections']for w in ['slope','j3']]
kernel(D,'SDIRK8DepthNineCleanSourceImpossible','allTransverseSectionUnits',jobs,'--emit'in sys.argv)
