from pathlib import Path
import json,sys
from stockpoly import kernel
D=Path(__file__).resolve().parent
jobs=[(b['p'],t['f'],t['w'])for b in json.loads((D/'controls.json').read_text())for t in b['ph']]
kernel(D,'SDIRK8DepthNineSourceProjectiveRegular','allOrderedRegularPivotUnits',jobs,'--emit'in sys.argv)
