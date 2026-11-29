from pathlib import Path
import runpy,sys
from math import lcm
from fractions import Fraction as Q
C=runpy.run_path(str(Path(__file__).resolve().parent.parent/'dirk12-twelve-scalar-unit-gap-obstruction'/'check.py'))
r=C['ratios'](); W=C['weights'](tuple(map(Q,range(12))));L=lcm(*(w.denominator for w in W));print('int weights',L,[int(w*L) for w in W])
Path(sys.argv[1]).write_text(str(len(r))+'\n'+''.join(f'{x.numerator} {x.denominator}\n' for x in r)+' '.join(str(int(w*L)) for w in W[2:])+'\n')
