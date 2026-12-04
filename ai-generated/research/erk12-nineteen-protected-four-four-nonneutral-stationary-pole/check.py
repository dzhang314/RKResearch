"""The primitive at the defective reflected Q-root must never vanish."""
from itertools import permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from lobatto import K,J,monic,roots
for earlier,later in permutations(range(5),2):
    P=monic(1-roots[k] for k in range(5) if k not in (earlier,later))
    assert J([K(0),*P],1-roots[later])
print('PASS all 20 original ordered Q-root choices: integral of y P(1-y) to 1-a is nonzero.')
