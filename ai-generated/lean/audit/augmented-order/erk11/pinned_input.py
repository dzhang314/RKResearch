"""Read the exact archived source artifacts without writing to the Git checkout."""
from hashlib import sha256
from pathlib import Path
import os, subprocess

REF = "bcd8fc0d5"
PREFIX = "ai-generated/research/erk-signed-reverse/"
DIGESTS = {
    "augmented_span.py": "3f6d029f7b2dcb0ccca1330529c01ea45f9b7c1c605b928254822f6fc08e5ecf",
    "tableau-11-weighted.json": "5e674b8cff3abc9d9a20f59a080be13665f8bddd3d58774949dc059cc993cce6",
    "witness-11-weighted.json": "cab0e5c0c9cd3022babc72f26894565ca0f651f86d280ad67a221f1c287079fa",
}

def read(name):
    repo = Path(os.environ["RK_REPO"]).resolve()
    data = subprocess.check_output(
        ["git", "-C", str(repo), "show", f"{REF}:{PREFIX}{name}"])
    if sha256(data).hexdigest() != DIGESTS[name]:
        raise ValueError(f"pinned content mismatch: {name}")
    return data
