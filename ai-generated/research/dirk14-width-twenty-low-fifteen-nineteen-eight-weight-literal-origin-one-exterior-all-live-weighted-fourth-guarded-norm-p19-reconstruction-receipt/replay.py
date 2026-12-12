#!/usr/bin/env python3
"""Reproduce the sealed guarded norm from its exact paired value ledger."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys

PARENT=("dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
        "one-exterior-all-live-weighted-fourth-guarded-norm-p19-reconstruction")
FROZEN="090a166564bf443871a77131fa599e20f7df8bf5540a9b961d11d926933ce37b"
SOURCE="6b5a6d36823c4bada0573610ceb99be5860dea0d40cc8d2c1e8e406d7081045e"
LEDGER="d34f259b39610746c73737d0cd37c790ce8dcacf9031cfe8819836adf33be66f"
OUT="d0484f4598fd6144ae6e7b5648c77f374114fb70939b9caca2fbda9257120e7d"
sha=lambda b:hashlib.sha256(b).hexdigest()


def main():
    assert len(sys.argv)==2
    own=Path(__file__).resolve().parent
    ledger=Path(sys.argv[1]).resolve(strict=True)
    assert ledger.is_dir()
    sums=(own/"LEDGER.SHA256SUMS").read_bytes()
    assert sha(sums)==LEDGER
    for row in sums.decode("ascii").splitlines():
        h,n=row.split(maxsplit=1)
        assert sha((ledger/n).read_bytes())==h
    roots=tuple(Path(r).resolve() for r in os.environ.get("RK_M5_INPUT_ROOTS",str(own.parent)).split(os.pathsep))
    folder=next(r/PARENT for r in roots if (r/PARENT/"SHA256SUMS").is_file() and
                sha((r/PARENT/"SHA256SUMS").read_bytes())==FROZEN)
    for row in (folder/"SHA256SUMS").read_text().splitlines():
        h,n=row.split(maxsplit=1)
        assert sha((folder/n).read_bytes())==h
    assert sha((folder/"norm.py").read_bytes())==SOURCE
    want=(own/"expected-reconstruction.txt").read_bytes()
    assert sha(want)==OUT
    env=dict(os.environ,RK_M5_INPUT_ROOTS=os.pathsep.join(map(str,roots)))
    got=subprocess.run(["bash",str(folder/"norm.sh"),"reconstruct",str(ledger)],
                       cwd=folder,env=env,capture_output=True,timeout=70)
    if got.returncode!=0 or got.stdout!=want or got.stderr:
        sys.stdout.buffer.write(got.stdout)
        sys.stderr.buffer.write(got.stderr)
        raise RuntimeError("reconstruction stdout, stderr, or exit status differs")
    sys.stdout.buffer.write(got.stdout)


if __name__=="__main__":
    main()
