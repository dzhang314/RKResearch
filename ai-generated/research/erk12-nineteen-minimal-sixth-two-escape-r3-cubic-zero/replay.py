"""Paid marked-to-unmarked upper transfer at the already integral prime-29 place."""
from pathlib import Path
from runpy import run_path
import sympy as s

d = run_path(str(Path(__file__).resolve().parent.parent /
                 "erk12-nineteen-minimal-sixth-r4-common-pole" / "replay.py"))
p, a0, Z, Q, H, stop = (d[k] for k in ("p", "a0", "Z", "Q", "H", "stop"))
assert (p,a0,stop)==(29,0,4)
J=s.Poly(sum(int(c)*pow(j+1,-1,p)*Z**(j+1)
             for (j,),c in (H*s.Poly(Z,Z,modulus=p)).terms()),Z,modulus=p)
V,rem=(s.Poly(J.eval(stop),Z,modulus=p)-J).div(s.Poly(Z-stop,Z,modulus=p))
assert rem.is_zero and V.degree()==3 and Q.degree()==3
assert [int(v)%p for v in V.all_coeffs()]==[7,22,24,9]
assert V==d["U"] and Q.resultant(V)%p==19
print("distinct upper t*H has the same degree-three reduction at a0=0; resultant 19")
