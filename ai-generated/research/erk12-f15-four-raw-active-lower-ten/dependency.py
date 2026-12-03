"""Pin the physical degree-eight old decoder before import."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
name = "erk12-f15-degree-eight-truthful-head"
prefix = ROOT.parent / name
if not prefix.is_dir():
    prefix = Path(environ["RK_RESEARCH_DIR"]) / name
manifest = prefix / "MANIFEST.sha256"
assert sha256(manifest.read_bytes()).hexdigest() == (
    "b04eb994b7cca0cd44be203f19a183cef865aac008d38fe4c5ab419c04dfe99f"
)
for line in manifest.read_text().splitlines():
    digest, fn = line.split()
    assert sha256((prefix / fn).read_bytes()).hexdigest() == digest
sys.path.insert(0, str(prefix))
