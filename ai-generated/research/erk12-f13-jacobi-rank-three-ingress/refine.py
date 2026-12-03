"""Optional discovery-only refinement of the rational center."""
from mpmath import mp
import json
from formula import formula
mp.dps=182
root=mp.findroot(lambda *v:formula(*v),tuple(map(mp.mpf,[
'1.6371479470463681','0.47307402937567294','0.690981895043488','0.265575603264646'])),
    tol=mp.mpf('1e-173'),maxsteps=40)
print(json.dumps({"pivot":0,"center":[mp.nstr(x,160)for x in root]},indent=2))
