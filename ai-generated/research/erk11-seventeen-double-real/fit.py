from pathlib import Path
from finish import equations
import json,mpmath as mp
mp.mp.dps=275;Q=lambda n,d=1:mp.mpf(n)/d
f=lambda *v:tuple(equations(v,Q)[0])
x=list(map(mp.mpf,('.19425433807992892','.09907508522989091','.79792285977815216','.66094552063851897','.86275686068441898','.88428521937981355','.59343221212821530','.72098521940066996')))
root=mp.findroot(f,x,solver='mdnewton',tol=mp.mpf('1e-251'),maxsteps=15)
J=mp.calculus.optimization.MDNewton(mp.mp,f,root,verbose=False,norm=lambda x:mp.norm(x,'inf')).J(*root);M=mp.inverse(J)
bits=800;D=1<<bits
data={'bits':bits,'radius_exponent':230,'center':[int(mp.nint(v*D))for v in root],'inverse':[[int(mp.nint(v*D))for v in row]for row in M.tolist()]}
Path(__file__).with_name('root.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
print('ordinary-real direct root',list(map(lambda v:mp.nstr(v,20),root)),'max',mp.nstr(max(map(abs,f(*root))),6))
