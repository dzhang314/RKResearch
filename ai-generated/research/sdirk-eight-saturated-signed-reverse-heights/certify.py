"""Signed reverse physical equations expanded with a zero-allowed original weight; verify masks against public finite sources."""
from pathlib import Path
from itertools import combinations
from flint import fmpz_mpoly_ctx
import json
q=fmpz_mpoly_ctx.get(('g','t','u','v','b0','b1','x','y','a','b','k','z','m','n'));g,t,u,v,b0,b1,x,y,a,b,k,z,m,n=q.gens()
# At a true input pair normalized only on the nonzero first two signed coordinates:
# v=b1*M21, b0*M20=2tu-v, b1*t=b0*M10. We retain u even when u=0.
d0= g**2;d1=g**2+2*g*t-t**2 # twice normalized signed defects at source,first.
d2=u*(g**2+4*g*t-4*t**2)+2*v*t
nd2=(2*t*u-v)*d0+v*d1
B=g**2+2*g*t-t**2;ds=4*t*g**2-B*(2*g-t);n0=3*t-2*g
assert g**2*(2*t)*d2-B*nd2==t*(v*ds-2*g**2*u*t*n0)
assert (v*ds-2*g**2*u*t*n0)*2*b0-(v*b1-2*t*u*b0)*2*g**2*n0==2*v*(ds*b0-g**2*n0*b1)
U=a*b0;V=b*b1;Y=U*x+V*y;Z=U*x**2+V*y**2
assert Z-y*Y==U*x*(x-y) and Z-x*Y==V*y*(y-x)
assert 2*k*((2*t-z)*Y-Z)+k*(2*Z-t*Y)==k*(3*t-2*z)*Y
print('zero-allowed original weight and signed donor identities confirmed over the integer coefficient ring')
R=Path(__file__).resolve().parent;d=json.loads((R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text());M=set(range(1,7))
cases=[]
for dbl in combinations(range(1,5),2):
 S=M-set(dbl);ref=sorted(7-i for i in S);k=''.join(map(str,ref));f=set(d['rawResultantFactorization'][k])-{'g','L'};ret=f & ({'d42'} if ref[:3]==[1,2,3] else set())
 cases.append((dbl,ret));print('forward double heights',dbl,'reverse singleton set',k,'retained',sorted(ret))
assert {s for s,f in cases if f}=={(1,2),(1,3),(2,3)}
print('reverse singleton suffix alone excludes (1,4),(2,4),(3,4); three opposite suffixes d42 only; earlier exclusions remain separate')
