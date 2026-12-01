from pathlib import Path
import sys
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-quarter-diagonal-impossible'));from fibre import certify
if __name__=='__main__':certify(D,6)
