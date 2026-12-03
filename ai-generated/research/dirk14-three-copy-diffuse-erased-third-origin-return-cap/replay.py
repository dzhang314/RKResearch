from hashlib import sha256
from pathlib import Path
from subprocess import check_output
from sys import argv, executable
import sympy as sp

root = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parents[1]
for name, digest in (
    ("diffuse-erased-third-sixth-cap", "8318d9ec63825ddad743b1cfce4bc51d474e67d277348b7378dbf29702c8c855"),
    ("diffuse-origin-return-after-two-cap", "5640ccc8d6441eff6ccd2a87c3c1a07b60208d534c7cc10b51beb33b07b4ce47"),
):
    p = root / ("dirk14-three-copy-" + name)
    m = (p / "SHA256SUMS").read_bytes()
    assert sha256(m).hexdigest() == digest
    for line in m.decode().splitlines():
        h, f = line.split()
        assert sha256((p / f).read_bytes()).hexdigest() == h
    assert check_output([executable, "-B", "replay.py"], cwd=p) == (p / "expected.txt").read_bytes()

r,u,z,Y=sp.symbols("r u z Y")
d3 = sp.Rational(3,2)+(2*r-1)*(Y-1)/(2*(u-1))
assert sp.cancel(d3.subs(Y,u)-1-r)==0
assert sp.cancel(d3.subs(Y,0)-1-r+u*(2*r-1)/(2*(u-1)))==0
for j in range(1,5):
    a=sp.integrate((Y-z)*Y**j,(Y,0,z))
    assert sp.expand(a+z**(j+2)/((j+1)*(j+2)))==0
Ar=r*r-4*r+1; Kr=5*r*r-14*r+5
numerator=(z-u)*z**3*(z-r)*(z-1)*(Ar*z+r*(r+1))**3
obj=sp.Poly(numerator,z)
assert min(k[0] for k,c in obj.terms())==3
assert sp.factor(obj.nth(3))==-r**4*u*(r+1)**3
print("Original third-erased and two-origin replays match the pinned immutable bytes.")
print("Immediate return forces the false guarded d3 equality; a sixth-row return contradicts exact degree three.")
