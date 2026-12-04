"""Actual original size-nine residual for the fixed two-echo continuation."""
from pathlib import Path
from os import environ
from hashlib import sha256
import importlib.util
repo=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
base=repo/'erk12-quadratic-h-grade-eight'
mf=(base/'MANIFEST.sha256').read_bytes()
assert sha256(mf).hexdigest()=='64cb652e641d89c0957903eb2d7fc140839c05d62e1a0601660abbe4ba1c470e'
for line in mf.decode().splitlines():
    sha,name=line.split()
    assert sha256((base/name).read_bytes()).hexdigest()==sha
sp=importlib.util.spec_from_file_location('quadratic_pinned',base/'verify.py')
M=importlib.util.module_from_spec(sp)
sp.loader.exec_module(M)
A14,r3,q4,q5,c,e,F,P,Z,O=(getattr(M,name)for name in ('A14','r3','q4','q5','c','e','F','P','Z','O'))

# Through-grade-nine audit of the two-distinct-clock donor echo.
# The putative stage15 is an honest duplicate at e, and stage16 is
# a duplicate at a second prior honest clock y (all such clocks are nonunit).
# Both old x copies have the same actual primitive through child size six.
assert all(P.dot(A14[12],F(t)[:12])==P.dot(A14[13],F(t)[:13])
           for S in P.layers[:6]for t in S)
oldidx=[0,6,7,9,10,12]
weights=P.rule([c[j]for j in oldidx]+[e],3)
assert weights[-1]!=0
oldweights=weights[:-1]
baseweights=P.lift(14,oldidx,oldweights)
ticks=P.layers[5]
def roof_error(y,t0):
    vv=F(t0)
    qA=P.dot(q4,vv)
    qCA=qA-4*P.dot(q5,vv)
    tail=sum((g*(x-e)*(x-y)*P.dot(A14[i],vv[:i])
              for i,(g,x) in enumerate(zip(baseweights,c,strict=True))),Z)
    return 6*((e+y)*qCA-e*y*qA+tail)-P.beta(8,3)
assert all(roof_error(O,t0)==0 for t0 in ticks)
t0=((),)
for _ in range(4):t0=(t0,)
assert P.size(t0)==6
r0=roof_error(Z,t0)
assert r0!=0
print('two-clock echo chain-six coefficient for (1-y):',r0)
print('only the unavailable unit duplicate kills every size-nine two-leaf unary-child mark')
