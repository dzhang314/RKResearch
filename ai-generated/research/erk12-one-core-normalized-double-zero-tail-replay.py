"""Fixed normalized-σ, double-zero total tests after the shared same-clock guard."""
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
import sys

assert len(sys.argv)==3
path=Path(sys.argv[1])
src=path.read_bytes()
assert sha256(src).hexdigest()=="9ac52811ddcbae7c70ae1ea83a25f3885a837e9ff46d6392c0ef3b620446bd0f"
sys.argv=sys.argv[1:]
ns={"__name__":"__main__"}
exec(compile(src,str(path),"exec"),ns)
q,grid,forms=(ns[k] for k in ("q","grid","forms"))
assert q==113 and grid==[7,21,57,93,107]
inv=lambda j:pow(j%q,-1,q)

def det3(col):
    (a,b,c),(d,e,f),(g,h,i)=col
    return (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))%q

cross,cut=[],[]
for a in grid:
    for c,d in combinations([y for y in grid if y!=a],2):
        J,G,(u,t)=forms(a,c,d,q,grid)
        # Divide the shared J,G entries by their common factor 120 at a unit.
        k=(J(u)*G(t)-J(t)*G(u))*inv(120**2)%q
        cross.append(k)
        cols=[]
        for y in (a,c,d):
            M=y*y*(6*y*y-15*a*y+10*a*a)*inv(120)%q
            IM=y**3*(2*y*y-6*a*y+5*a*a)*inv(240)%q
            cols.append((M,y*M,IM))
        z=det3(cols)
        assert k and z
        cut.append(z)
res=[(len(x),prod(x)%q) for x in (cross,cut)]
assert res==[(30,47),(30,12)]
print(q,res)
