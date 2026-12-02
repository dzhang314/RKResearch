"""Fixed primitive and genuine p-pole residue checks."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = spec_from_file_location("packed_donors", source)
R = module_from_spec(spec)
spec.loader.exec_module(R)


def check(prime, expected):
    xs = R.split(prime)
    vals, poles = [], []
    for p in xs:
        G = R.divlin(R.D,p)
        JXG = R.J([0]+G)
        R.unit(p*R.ev(G,p),prime)
        vals.extend(R.md(R.ev(JXG,z),prime) for z in xs)
        poles.append(R.md(R.ev(JXG,p)-Q(p*p,6)*R.ev(G,p),prime))
    assert len(vals)==25 and len(poles)==5 and all(vals) and all(poles)
    assert (prod(vals)%prime,prod(poles)%prime)==expected
    print(f"25 actual fixed primitives / 5 p-pole residues {expected} mod {prime}")


if __name__ == "__main__":
    check(181, (164,58))
    check(479, (283,32))
