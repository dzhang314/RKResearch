from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts'));from stockpoly import kernel
kernel(D,'SDIRK8DepthEightCentralImpossible','bothFourthFitsExcludedEverywhere',json.loads((D/'fibres.json').read_text())['units'],'--emit'in sys.argv)
