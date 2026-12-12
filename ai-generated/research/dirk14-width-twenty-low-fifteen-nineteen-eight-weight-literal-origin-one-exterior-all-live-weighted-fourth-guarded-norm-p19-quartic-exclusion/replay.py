#!/usr/bin/env python3
"""Compare the fixed quartic gcd quotient to its literal output."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys

BASE=("dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
      "one-exterior-all-live-weighted-fourth-guarded-norm-p19-reconstruction")
PINS={BASE:"090a166564bf443871a77131fa599e20f7df8bf5540a9b961d11d926933ce37b",
      BASE+"-receipt":"307ece3912d794e8c2730254cdbb9b5caf7880b31eb6c915a451e3d984f12f1a"}
SOURCE="399ea26972b8d6563b4a54c27259e20714bc322391ab8678c3479b1b025d275c"
INPUT="d0484f4598fd6144ae6e7b5648c77f374114fb70939b9caca2fbda9257120e7d"
EXPECTED="ab4214df1935daca5a62a57984de57e01bdfb4ad714d2c4a4669eb9218763820"
h=lambda x:hashlib.sha256(x).hexdigest()


def main():
    assert len(sys.argv)==1
    own=Path(__file__).resolve().parent
    roots=tuple(Path(p).resolve() for p in os.environ.get(
        "RK_M5_INPUT_ROOTS",str(own.parent)).split(os.pathsep))
    def folder(name):
        d=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file()
               and h((r/name/"SHA256SUMS").read_bytes())==PINS[name])
        for row in (d/"SHA256SUMS").read_text().splitlines():
            digest,n=row.split(maxsplit=1)
            assert h((d/n).read_bytes())==digest
        return d
    p=folder(BASE)
    transcript=folder(BASE+"-receipt")/"expected-reconstruction.txt"
    assert h(transcript.read_bytes())==INPUT and h((p/"filter4.py").read_bytes())==SOURCE
    expected=(own/"expected-filter4.txt").read_bytes()
    assert h(expected)==EXPECTED
    env=dict(os.environ,RK_M5_INPUT_ROOTS=os.pathsep.join(map(str,roots)))
    t=subprocess.run(["bash",str(p/"filter4.sh"),str(transcript),INPUT],
                     cwd=p,env=env,capture_output=True,timeout=70)
    if t.returncode!=0 or t.stdout!=expected or t.stderr:
        sys.stdout.buffer.write(t.stdout)
        sys.stderr.buffer.write(t.stderr)
        raise RuntimeError("quartic filter exact output mismatch")
    sys.stdout.buffer.write(t.stdout)


if __name__=="__main__":
    main()
