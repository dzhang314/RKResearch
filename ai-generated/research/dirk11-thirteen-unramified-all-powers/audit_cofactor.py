"""Regenerate the cofactor ingress in the *whole* residue field at 9049."""
from pathlib import Path
import json, subprocess, sys
from tempfile import TemporaryDirectory
from flint import nmod_poly

here=Path(__file__).resolve().parent
old=here.parent/'dirk11-thirteen-k3-unramified-9049'
proj=here.parent/'dirk11-thirteen-weighted-first-two-ghost-degree360'
p=9049
D=nmod_poly([int(n)%p for n in json.loads((old/'d360.json').read_text())],p)
X=nmod_poly([0,1],p)
assert D.degree()==360 and D.gcd(D.derivative())==1
u=X
for i in range(1,361):
    u=u.pow_mod(p,D)
    if i in (360//2,360//3,360//5): assert D.gcd(u-X)==1
assert u==X
with TemporaryDirectory() as td:
    out=Path(td)/'seed.json'
    subprocess.run([sys.executable,'-B',str(proj/'check-regular.py'),str(proj/'physical.txt'),
        '--factor','360','--whole-mod','9049','--clock-seed',str(out)],check=True)
    known=here.parent/'dirk11-thirteen-k3-clock-field/seed-9049.json'
    assert out.read_bytes()==known.read_bytes()
print("Full-degree irreducibility and byte-identical exact-branch cofactor seed checked.")
