from hashlib import sha256
from math import prod
from pathlib import Path
import sys

provider = Path(sys.argv[1])
source = provider.read_bytes()
assert sha256(source).hexdigest() == "a25fc519c556503b4fb7bb9237ca0cf7aded812c0bc61ab0a86c2d3842daf7de"
sys.argv = [str(provider), *sys.argv[2:]]
old = {"__name__":"__main__","__file__":str(provider)}
exec(compile(source,str(provider),"exec"),old)

p=283
roots=old["split"](p,[69,106,142,178,215])
forms=old["reduction_globals"]["distinct"]["forms"]
inv=lambda x:pow(x%p,-1,p)
vals=[[],[]]
for a,c,u,t,b in old["proper_roles"](roots):
    d=a*u*t*inv((a-u)*(a-t)+u*t)%p
    J,G,_=forms(a,c,d,p,(a,c,d,u,t))
    for e in (b,c,u,t):
        qr=(1+e)*inv(2)%p
        for r in (1,*(x for x in (b,c,u,t) if x!=e)):
            v=(J(qr)*G(r)-J(r)*G(qr))%p
            assert v
            vals[int(r!=1)].append(v)
counts=[len(v) for v in vals]
products=[prod(v)%p for v in vals]
assert (counts,products)==([240,720],[187,3])
print("distinct-ten proper-critical",p,counts,products)
