"""Exact symbolic old quadratic gate and an independent actual rooted-path census."""
import subprocess,sys
from pathlib import Path
from functools import lru_cache
import sympy as S

p=Path(__file__).resolve().parents[1]/'erk12-twenty-f10-r4-eight-onmesh'/'verify.py'
# Import the sibling and replay its exact rational forward read verification.
from importlib.util import spec_from_file_location,module_from_spec
sp=spec_from_file_location('onmesh_exact_math',p)
base=module_from_spec(sp);sp.loader.exec_module(base);base.forward()

a,b,d,U,V,W=S.symbols('a b d U V W', nonzero=True)
e2=-a*a/2
e3=-U*e2*(d-a)/(V*(d-b))
e4=U*e2*(b-a)/(W*(d-b))
t=(e3+b*b/2)/a
r1=d*d/2+e4
M3=U*a**3+V*b**3+W*d**3
r2=(M3/3-V*t*a*a)/W
q=(r2-a*r1)/(b*(b-a))
p=(r1-q*b)/a
assert S.cancel(U*e2+V*e3+W*e4)==0
assert S.cancel(U*a*e2+V*b*e3+W*d*e4)==0
assert S.cancel(V*t*a*a+W*(p*a*a+q*b*b)-M3/3)==0
N=U**2*a**5-U**2*a**4*d+U*V*a**3*b**2+2*U*V*a**3*b*d+U*V*a**2*b**3\
  -6*U*V*a**2*b**2*d+2*U*V*a*b**3*d+3*U*W*a**3*d**2-5*U*W*a**2*d**3\
  +2*U*W*a*d**4+V**2*b**5-V**2*b**4*d+3*V*W*b**3*d**2-5*V*W*b**2*d**3+2*V*W*b*d**4
assert S.cancel(V*t*e2+W*(p*e2+q*e3)-a*N/(12*V*b*(a-b)*(b-d)))==0
assert S.Poly(N,U,V,W).total_degree()==2
print('Exact cubic-word weighted payment is the displayed guarded homogeneous quadratic.')

@lru_cache(None)
def size(t):
    return 1+sum(map(size,t))
def graft(t):
    yield tuple(sorted(t+((),)))
    for i,c in enumerate(t):
        for q in graft(c):
            yield tuple(sorted(t[:i]+(q,)+t[i+1:]))
def paths(t):
    terms=[];W=''
    s=size(t)
    while (hi:=[u for u in t if size(u)>=6]):
        assert len(hi)==1
        u=hi[0]
        W='X'*(size(t)-1-size(u))+W
        assert len(W)==s-1-size(u)
        terms.append((u,W))
        W='L'+W
        t=u
    return terms

trees=[()]
seen=[1]
counts=[0]*4
for n in range(2,12):
    trees=sorted({q for t in trees for q in graft(t)})
    seen.append(len(trees))
    for t in trees:
        seq=paths(t)
        used=set()
        for i,(u,w) in enumerate(seq):
            if i in used:continue
            if len(w)<=2:counts[0]+=1;continue
            if len(w)==3 and size(u)==7 and len(u)==1:
                assert i+1<len(seq) and seq[i+1]==(u[0],'L'+w) and size(u[0])==6
                used.add(i+1);counts[3]+=1;continue
            if len(w)==3:
                assert size(u)==6 or size(u)==7 and len(u)>1
                counts[1]+=1;continue
            assert len(w)==4 and w.startswith('X') and size(u)==6
            counts[2]+=1
assert seen==[1,1,2,4,9,20,48,115,286,719,1842]
assert all(counts)
print('Exact source-path census over',sum(seen),'trees: lower, cubic, clock-four, coupled-pair counts',counts)
