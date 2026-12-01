"""Locate and pin the unmodified exact nodal construction."""
from hashlib import sha256
from pathlib import Path
import sys
P=Path(__file__).resolve().parent.parent/'erk12-f8-r4-s8-forward-midpoint-origin-placement'
f=P/'nodal.py'
assert sha256(f.read_bytes()).hexdigest()=='1363fbeae1227961675a8fb69a5ff63a84bb7c67384ce9a939e4f8fd8dfe374f'
sys.path.insert(0,str(P))
