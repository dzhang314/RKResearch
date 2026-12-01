from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts'));from stockpoly import kernel
jobs=[(b['p'],t['f'],t['w'])for b in json.loads((D/'controls.json').read_text())for t in b['proof']]
kernel(D,'SDIRK8DepthNineSourceProjectiveSingular','allRemainingNonverticalUnits',jobs,'--emit'in sys.argv)
