from pathlib import Path
import sys
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-quarter-diagonal-impossible'));from matrix_kernel import emit
if __name__=='__main__':emit(D,6,'SDIRK8DepthNineSixthDiagonal')
