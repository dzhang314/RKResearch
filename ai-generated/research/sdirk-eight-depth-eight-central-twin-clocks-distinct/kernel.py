from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts'));from stockpoly import kernel
jobs=json.loads((D/'cover.json').read_text())['controlUnits']+json.loads((D/'fibres.json').read_text())['units']
kernel(D,'SDIRK8DepthEightCentralDistinct','centralTwinArithmetic',jobs,'--emit'in sys.argv)
