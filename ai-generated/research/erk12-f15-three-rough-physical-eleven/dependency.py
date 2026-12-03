"""Pinned real root for the original five combined equations."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
name = "erk12-f15-three-rough-five-equation-root"
base = ROOT.parent / name
if not base.is_dir():
    base = Path(environ["RK_RESEARCH_DIR"]) / name
manifest = base / "MANIFEST.sha256"
assert sha256(manifest.read_bytes()).hexdigest() == (
    "95d19eb24be35c62c6ae707acbea29e255517e6ced19a023862d025665125fd1"
)
for line in manifest.read_text().splitlines():
    digest, fn = line.split()
    assert sha256((base / fn).read_bytes()).hexdigest() == digest
sys.path.insert(0, str(base))
