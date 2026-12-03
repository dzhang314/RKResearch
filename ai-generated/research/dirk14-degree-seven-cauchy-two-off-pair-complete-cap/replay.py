from hashlib import sha256
from pathlib import Path
import subprocess,sys

root=Path(__file__).resolve().parents[1]
leaves=(
    ("first-pure-self-cap","273c899a9fd2bd15c1d0be5bddc9e296a3ca19fca01c5e2c495ceaf386a896fb"),
    ("exceptional-fourth-gate","9fc35027ee40f8f86c31bc92a15d16024c0eecd5b4580f8433ff8a2fb6b39456"),
    ("lost-first-tap-fifth-cap","7bb14991e9cdeb9affcd12d23fc2b0af67a6e9ef976e5f3787e67071fae84217"),
    ("fourth-return-cap","8baefc6a4a9b5c990b05de98dd0fae2bb11982880a70d28c9269a21a946eb785"),
)
for name,sha in leaves:
    leaf=root/("dirk14-degree-seven-cauchy-"+name)
    m=(leaf/"SHA256SUMS").read_bytes()
    assert sha256(m).hexdigest()==sha
    for L in m.decode().splitlines():
        h,f=L.split(maxsplit=1)
        assert sha256((leaf/f.strip()).read_bytes()).hexdigest()==h
    out=subprocess.check_output([sys.executable,"-B",str(leaf/"replay.py")],cwd=leaf)
    assert out==(leaf/"expected.txt").read_bytes()
    print(name+": manifest and original exact replay PASS")
print("All fourth-row cases are covered in the stated all-live two-off-pair topology.")
