from pathlib import Path
from hashlib import sha256
import sys
D=Path(__file__).resolve().parents[1]
pins={
'dirk14-six-measured-eight-central-cuts-real-order-twelve':'aaaf9904fff56ba3ca5386d297dc31cbcdd1d50dfa4a50e5db8173d4ebda9618',
'dirk14-eight-row-five-rough-moving-real-inlet':'b8e7522fed89f63d49f5da808564997fe155c2494c01997ce675bb89be54d2aa',
'dirk14-four-rough-spectral-center-fourteen-cuts':'bb1f499225bbdd55989d60166b69c3ab27993cee88fc9f9c50a9ef18d066fc33',
'dirk14-seven-row-four-rough-forward-inlet-rigidity':'01acdcddd79747323eca0bb1eddb3a53bd671819f142bbe8b018c5c17f7b1e42',
'dirk14-three-rough-clock-classification-and-center-inlet-veto':'64b3fc4f5aa940a02285491f727f37aff0aeac4d387b075587c4e7fe99ca8844'}
def pin(name):
    d=D/name; m=(d/'SHA256SUMS').read_bytes();assert sha256(m).hexdigest()==pins[name]
    for line in m.decode().splitlines():
        dg,f=line.split();assert sha256((d/f).read_bytes()).hexdigest()==dg
    return d
