from pathlib import Path
from nine import circuit
import json,mpmath as mp
mp.mp.dps=205;Q=lambda n,d=1:mp.mpf(n)/d
f=lambda *v:tuple(circuit(v,Q)[0])
x=[3-mp.sqrt(5),1.1194772610611816,.8400984155489369,.34281062841471094,1.031750896030395,-.5969256497903448,-.4678757588597071]
root=mp.findroot(f,x,solver='mdnewton',tol=mp.mpf('1e-180'),maxsteps=30)
M=mp.inverse(mp.matrix([[mp.diff(lambda t:f(*[t if i==k else root[i]for i in range(7)])[l],root[k])for k in range(7)]for l in range(7)]))
bits=624;D=1<<bits
data={'bits':bits,'radius_exponent':190,'center':[int(mp.nint(v*D))for v in root],'inverse':[[int(mp.nint(v*D))for v in row]for row in M.tolist()]}
Path(__file__).with_name('root.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
print('regular direct physical donor root',list(map(lambda a:mp.nstr(a,18),root)),'max',mp.nstr(max(map(abs,f(*root))),5))
