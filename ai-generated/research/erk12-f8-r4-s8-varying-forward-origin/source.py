"""Locate and pin the shared exact origin-third nodal construction."""
from hashlib import sha256
from pathlib import Path
import sys
d=Path(__file__).resolve().parent.parent/'erk12-f8-r4-s8-forward-midpoint-origin-placement'
assert sha256((d/'nodal.py').read_bytes()).hexdigest()=='1363fbeae1227961675a8fb69a5ff63a84bb7c67384ce9a939e4f8fd8dfe374f'
sys.path.insert(0,str(d))
