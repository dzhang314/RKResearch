"""Compare all coefficient records; SHA is a compact receipt, not the comparison."""
from hashlib import sha256
import json,sys
sys.dont_write_bytecode=True
from allroots import phase as primary
from independent import phase as replay
for p in (1009,1013,1033):
    for u in (1,2):
        a=primary(u,p)
        b=replay(u,p)
        assert a==b and len(a["units"])==21,(u,p)
        wire=json.dumps(a,sort_keys=True)
        if "--json" in sys.argv:print(wire)
        else:print(u,p,a["degree"],len(a["units"]),sha256(wire.encode()).hexdigest(),flush=True)
