"""Exact reuse of the fixed sextic with the literal a13 zero-tap gate."""
from importlib.util import module_from_spec, spec_from_file_location
from flint import nmod_poly
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-four-honest-complete" / "replay.py")
spec = spec_from_file_location("four_honest", source)
S = module_from_spec(spec)
spec.loader.exec_module(S)


def check(prime, expected):
    results = []
    for p in S.ROOTS[prime]:
        data = S.build(prime,p)
        hs = data["hs"]
        x = nmod_poly([0,1],prime)
        RF = data["norm"](data["F"])
        RA = data["norm"](data["aGuard"])
        assert (RF.degree(),RA.degree()) == (192,48)
        q, remainder = divmod(RF,RA**3*(x-1)**30*prod((x-k)**3 for k in hs))
        assert remainder.is_zero() and q.degree() == 6
        for a in hs:
            gate = ((data["Z"]*data["V"][a]+data["Y"]*data["S"][a])
                    % data["E"])
            norm = data["norm"](gate)
            assert norm.degree() == 132
            value = int(q.resultant(norm)) % prime
            assert value
            results.append(value)
    assert len(results) == 20 and prod(results)%prime == expected
    print(f"20 exact sextic / degree-132 resultants {expected} mod {prime}")


if __name__ == "__main__":
    check(1013,18)
    check(1549,849)
