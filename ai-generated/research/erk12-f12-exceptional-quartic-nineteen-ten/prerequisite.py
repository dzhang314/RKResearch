"""Pin the canonical prior physical helper source; no solver or cached output import."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sys
name="erk12-f12-quartic-adjoint-moving-nineteen-ten"
repo=Path(environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
source=repo/name
if not source.is_dir():source=Path(__file__).resolve().parent.parent/name
m=(source/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="cfb0e21f15496b9602865804a5fe42f4a8906aaf53e175cfaedac6197908e7d3"
for line in m.decode().splitlines():
    h,f=line.split()
    assert sha256((source/f).read_bytes()).hexdigest()==h
sys.path.append(str(source))
