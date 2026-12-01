from pathlib import Path
import sys,json
from stockeq import emit
D=Path(__file__).resolve().parent;emit(D,'SDIRK8DepthEightLongPrefixMasses','bothAllSixPrefixMassCalibrations',json.loads((D/'controls.json').read_text()),'--emit'in sys.argv)
