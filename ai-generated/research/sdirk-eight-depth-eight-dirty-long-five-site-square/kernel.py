from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-eight-long-prefix-mass-calibration'))
from stockeq import emit
emit(D,'SDIRK8DepthEightDirtyLongFiveSquare','allSixPhysicalSquaredReadings',json.loads((D/'controls.json').read_text()),'--emit'in sys.argv)
