from pathlib import Path
import subprocess
import sys

research = Path(__file__).resolve().parent.parent
for suffix in [
    "weighted-eight-prefix-unit",
    "weighted-eight-third-score",
    "weighted-eight-one-source-veto",
    "weighted-eight-twelfth-unit",
    "noninvariant-eighth-complete",
]:
    p = research / ("erk12-nineteen-two-head-linear-" + suffix) / "replay.py"
    subprocess.run([sys.executable, "-B", str(p)], check=True)
