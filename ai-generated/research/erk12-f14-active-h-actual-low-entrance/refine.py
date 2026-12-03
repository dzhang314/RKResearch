"""Optional rational-center refinement; not part of the rigorous existence replay."""
from mpmath import mp
from formula import gates
import json
mp.dps=192
d=mp.mpf('0.6218659398458911')
ra=[mp.mpf(t)/d for t in ('0.0791818842132188','0.21887187546856982','0.40931952734411053','0.5754290851525122')]
C=[mp.mpf(t)for t in ('0.45778245928360883','0.6218659398458911','1.2058999082676036','0.2983129044429078','0.5070618232980549')]+ra
r=mp.findroot(lambda *t:gates(*t),tuple(C),tol=mp.mpf('1e-175'),maxsteps=45)
print(json.dumps([mp.nstr(v,162)for v in r],indent=2))
