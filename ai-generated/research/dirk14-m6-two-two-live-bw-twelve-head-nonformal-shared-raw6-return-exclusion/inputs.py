"""Load the exact field coefficient residues from the two manifest-pinned inputs."""
import contextlib, io, os, pathlib, runpy, sys
from hashlib import sha256
HERE=pathlib.Path(__file__).resolve().parent
INPUTS={
    "front":"dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-raw6-return-finite",
    "back":"dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-four-inverse-poles",
}
def load_input(name,mode):
    table=dict(row.split("\t") for row in (HERE/"PINNED.tsv").read_text().splitlines()[1:])
    roots=os.environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(os.pathsep)
    packet=INPUTS[name]
    folder=next(pathlib.Path(r)/packet for r in roots
        if (pathlib.Path(r)/packet/"SHA256SUMS").is_file()
        and sha256((pathlib.Path(r)/packet/"SHA256SUMS").read_bytes()).hexdigest()==table[packet])
    saved_argv=sys.argv[:]
    sys.path.insert(0,str(folder))
    sys.argv=[str(folder/"gate.py"),mode]
    # These two independently versioned inputs both use an identically named
    # direct_number module; resolve it relative to each actual pinned packet.
    reset={m:sys.modules.pop(m,None) for m in ("direct_number","direct_rf")}
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            v=runpy.run_path(str(folder/"gate.py"))
    finally:
        sys.argv=saved_argv
        sys.path.pop(0)
        for m,old in reset.items():
            sys.modules.pop(m,None)
            if old is not None:
                sys.modules[m]=old
    return {k:v[k] for k in ("D","B1","B2","out")}
