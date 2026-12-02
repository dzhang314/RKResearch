import json
from pathlib import Path
from hashlib import sha256
from flint import fmpz_mpoly_ctx
U=fmpz_mpoly_ctx.get(('e1','e2','e3','e4','c','t'),'lex')
e1,e2,e3,e4,c,t=U.gens()
W=t**4-e1*t**3+e2*t**2-e3*t+e4
V=c**3+(t-e1)*c**2+(t*t-e1*t+e2)*c+(t**3-e1*t**2+e2*t-e3)
u=e1-c-t
v=e2-(c+t)*u-c*t
H=c*(u*u-6*v)+u*v
R=V.resultant(H,4)
print('inner terms',len(R),R.degrees(),flush=True)
N=W.resultant(R,5)
print('outer terms',len(N),N.degrees(),flush=True)
terms=[]
for exp,co in sorted(N.to_dict().items()):
    assert exp[4:]==(0,0)
    a=tuple(map(int,exp[:4]))
    assert sum((j+1)*k for j,k in enumerate(a))==36
    terms.append([list(a),int(co)])
s=json.dumps(terms,separators=(',',':'),sort_keys=True)
assert Path(__file__).with_name('norm.json').read_text()==s+'\n'
print(len(terms),'terms, total degree',max(sum(a) for a,c in terms),'SHA-256',sha256((s+'\n').encode()).hexdigest(),flush=True)
