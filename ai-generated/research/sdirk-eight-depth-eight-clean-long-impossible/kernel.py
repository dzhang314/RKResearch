from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts'));from stockpoly import kernel
kernel(D,'SDIRK8DepthEightCleanLong','allSixPhysicalProjectionGcdUnits',[j for v in json.loads((D/'controls.json').read_text()).values()for j in v['units']],'--emit'in sys.argv)
