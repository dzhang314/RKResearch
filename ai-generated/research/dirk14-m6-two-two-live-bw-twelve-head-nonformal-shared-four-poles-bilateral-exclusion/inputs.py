"""Get residual coefficients by replaying the exact manifest-pinned number field source."""
from fractions import Fraction as F
from pathlib import Path
import contextlib, io, os, runpy, sys
from hashlib import sha256

HERE=Path(__file__).resolve().parent
PACKET="dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-four-inverse-poles"

def load(mode):
    table=dict(line.split("\t") for line in (HERE/"PINNED.tsv").read_text().splitlines()[1:])
    roots=os.environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(os.pathsep)
    folder=next(Path(r)/PACKET for r in roots if (Path(r)/PACKET/"SHA256SUMS").is_file()
        and sha256((Path(r)/PACKET/"SHA256SUMS").read_bytes()).hexdigest()==table[PACKET])
    saved_argv=sys.argv[:]
    sys.path.insert(0,str(folder))
    sys.argv=[str(folder/"gate.py"),mode]
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            v=runpy.run_path(str(folder/"gate.py"))
    finally:
        sys.argv=saved_argv
        sys.path.pop(0)
    return {k:v[k] for k in ("D","B1","B2","out")}
