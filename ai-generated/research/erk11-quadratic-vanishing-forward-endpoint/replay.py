from pathlib import Path
import runpy
assert __debug__
prior = Path(__file__).resolve().parents[1] / "erk11-nonhalf-five-clean-vanishing-forward" / "projection.py"
s=runpy.run_path(str(prior))
r,y,sg,tt,N=(s[k] for k in ("r","y","sigma","tau","N"))
t=2+15*y/(2*(6*r-10))
v0=1-t*y
h=v0*v0-sg*v0+tt
assert not (6*r-10).p.gcd(N.p).degree()
assert not h.q.gcd(N.p).degree()
assert h.p.degree()==28 and N.p.degree()==276
assert h.p.gcd(N.p)==1
print(f"Forced terminal-clean hull numerator degree {h.p.degree()}, denominator degree {h.q.degree()}.")
print("Exact gcd with the prior degree-276 Gram norm is 1; no root or chronological choice remains.")
