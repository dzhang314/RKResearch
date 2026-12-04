"""True second Beta through ten, with a separate signed moment rank obstruction."""
from pathlib import Path
from os import environ
from hashlib import sha256
from functools import lru_cache
from math import prod
import sys
here=Path(__file__).resolve().parent
repo=Path(environ.get('RK_RESEARCH_DIR',here.parent))
n='erk12-seventeen-two-exception-nonunit-beta'
prior=here.parent/n
if not prior.is_dir():prior=repo/n
b=(prior/'MANIFEST.sha256').read_bytes()
assert sha256(b).hexdigest()=='f5ac164c9e287fb163c3b497253e9d55aa3205e0a015221517f63e7b286e23e5'
for line in b.decode().splitlines():
    h,f=line.split();assert sha256((prior/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(prior))
from verify import advance
from core import v,G,R,t,u,s,L,X,O,Z,nz,act,add_calc,scores,ck
eta,y,z=v.rational(1,200),v.rational(3,5),v.rational(7,10)
A16,q3,H16=advance(eta,y,z)
q2,H17=add_calc(A16,2,O,[Z]*16,q3,H16)
A17=act(A16,q2,q3,O)
res=scores(A17,q2,2,10)
assert len(res)==1205
for e in res.values():ck(e)
print('strict unit 17th, real second-Beta weight',q2[-1].str(16),
      'physical H17',H17.str(16),'all 1205 normalized rooted inputs replay')
@lru_cache(None)
def size(t):return 1+sum(size(u)for u in t)
@lru_cache(None)
def density(t):return size(t)*prod(density(u)for u in t)
def graft(t):
    yield tuple(sorted(t+((),)))
    for j,u in enumerate(t):
        for w in graft(u):yield tuple(sorted(t[:j]+(w,)+t[j+1:]))
@lru_cache(None)
def phi(t):
    cs=[phi(u) for u in t]
    return [prod((v.ev(r,c[:i])for c in cs),start=O)for i,r in enumerate(A17)]
layer={()};total=0
for n in range(1,11):
    for t1 in layer:ck(v.ev(q2,phi(t1))-v.beta(n-1,2)*n/density(t1))
    total+=len(layer)
    if n<10:layer={q for t1 in layer for q in graft(t1)}
assert total==1205
print('independent grafted unscaled original recursion: 1205 second-Beta inputs')
U=R(u)/s
D=[]
for m in (2,3):
    ck(v.fun((X-u)*G,m));ck(v.fun(X*(X-u)*G,m))
    D.append([v.fun(R,m)+v.fun(G,m)*U,v.fun(X*R,m)+u*v.fun(G,m)*U])
delta=D[0][0]*D[1][1]-D[0][1]*D[1][0]
nz(delta)
print('independent actual scalar/H deficit columns of Beta two and three:',delta.str(13))
