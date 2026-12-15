#!/usr/bin/env python3
"""Run the complete scoped nonproportional singleton exclusion."""
from pathlib import Path
from subprocess import run
import sys

if not __debug__:
    raise RuntimeError("Run this replay with Python assertions enabled.")
base = Path(__file__).resolve().parent
replays = (
    "sdirk16-weak-mean-nonproportional.py",
    "sdirk16-weak-mean-nonproportional-zero-response.py",
    "sdirk16-weak-mean-nonproportional-first-one-terminal.py",
    "sdirk16-weak-mean-nonproportional-first-zero-terminal.py",
    "sdirk16-weak-mean-nonproportional-fixed-missing.py",
    "sdirk16-weak-mean-nonproportional-second-old.py",
    "sdirk16-weak-mean-nonproportional-old-terminal.py",
    "sdirk16-weak-mean-nonproportional-missing-terminal.py",
    "sdirk16-weak-mean-nonproportional-fresh-terminal.py",
)
for name in replays:
    print(f"Replaying {name}", flush=True)
    run([sys.executable, "-B", str(base / name)], check=True)
print("All nine nonproportional singleton replays passed.")
