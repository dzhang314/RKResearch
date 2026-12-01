"""Pin both original exact source constructions."""
from hashlib import sha256
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent.parent
for path,digest in (
    ('erk12-f8-r4-s8-varying-forward-origin/varying.py', '5d611b1e71afa0edf58a9578c18b512353debf580c87a90022aae6a8c10a1673'),
    ('erk12-f8-r4-s8-forward-midpoint-origin-placement/nodal.py', '1363fbeae1227961675a8fb69a5ff63a84bb7c67384ce9a939e4f8fd8dfe374f'),
):
    assert sha256((ROOT/path).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(ROOT/'erk12-f8-r4-s8-varying-forward-origin'))
