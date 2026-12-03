"""Optional discovery-only refinement of the rational center."""
from mpmath import mp
import json
from formula import formula
mp.dps=175
root=mp.findroot(lambda *v:formula(*v),tuple(map(mp.mpf,[
'1.5881992920080121','0.43759581939125275','0.7027400695024949','0.7344243967353628'])),
    tol=mp.mpf('1e-165'),maxsteps=40)
print(json.dumps({"pivots":[2,0],"center":[mp.nstr(x,155)for x in root]},indent=2))
