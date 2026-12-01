from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts'));from stockpoly import kernel
data=json.loads((D/'controls.json').read_text())['units']+json.loads((D/'gauss-controls.json').read_text());kernel(D,'SDIRK8DepthNineFiniteTableaux','allFiniteTableauArithmeticReceipts',data,'--emit'in sys.argv)
