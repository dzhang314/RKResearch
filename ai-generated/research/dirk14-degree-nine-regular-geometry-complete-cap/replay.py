from contextlib import redirect_stdout
from io import StringIO
from os import environ
from pathlib import Path
from runpy import run_path
from hashlib import sha256
from flint import nmod_poly as NP,arb_poly as AP,arb_mat as M
here=Path(__file__).resolve().parent;root=Path(environ.get('RK_RESEARCH_DIR',here.parent))
p=root/'dirk14-degree-nine-full-ninth-triple-next-clock-cap'
assert sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='51934bbd5f43b7192d8a894070d2a04154c2db72d47172212ab2e370695cef09'
for line in (p/'SHA256SUMS').read_text().splitlines():
 h,f=line.split(maxsplit=1);assert sha256((p/f).read_bytes()).hexdigest()==h
buf=StringIO()
with redirect_stdout(buf):old=run_path(str(p/'replay.py'))
assert buf.getvalue()==(p/'expected.txt').read_text()
gg=[1,-27,225,-825,1485,-1287,429]
# Irreducibility modulo 31 by the Rabin criterion, kept independent of a
# library factorization at this step.
q=NP(gg,31);x=NP([0,1],31);assert q.degree()==6
assert pow(x,31**6,q)==x and all(q.gcd(pow(x,31**i,q)-x).degree()==0 for i in (2,3))
# All possible collisions with a Jacobi root among the first three proper nodes.
bb,rt,nz=old['bb'],old['d']['prev']['RR'],old['nz'];Y=AP([0,1]);h=old['h'];mins=[]
for s in rt:
 for i,a in enumerate(rt):
  if not (a<s or a>s):continue
  B=Y*(Y-s)*(Y-a);rs=[(B*Y**k).integral()for k in range(5)]
  vals=[r(a)-h(a)/nz(h(s))*r(s)for r in rs]
  z=M([[vals[i+j]for j in range(3)]for i in range(3)]).det();mins.append(abs(z).lower())
assert len(mins)==30 and min(mins)>bb('7e-22')
print('All 30 distinct Jacobi-anchor/first-three collisions have nonzero 3-by-3 determinants; the sextic scale polynomial is irreducible mod 31.')
run_path(str(here/'boundary.py'))
n=run_path(str(here/'pencil.py'))
poss=set(range(76))
for p,sv,want in ((541,391,[5,5,5,9,17,17,17]),(571,324,[1,2,9,11,11,11,12,18]),(577,549,[1,2,72])):
 x=NP([0,1],p);jj=NP(gg,p);S,r=divmod(jj,x-sv);assert not r and jj.derivative()(sv) and jj.gcd(jj.derivative()).degree()==0
 mm,det=n['pencil'](p,sv);assert mm==105
 pol=n['interpolation']([det(i)for i in range(mm+1)],p);assert pol.degree()==105 and int(pol(mm+11))==det(mm+11)
 f,r=divmod(pol,S**6);assert not r and f.degree()==75
 assert f.gcd(f.derivative()).degree()==f.gcd(S).degree()==0
 lc,fac=f.factor();assert lc
 g=NP([int(lc)],p);ds=[]
 for a,e in fac:
  assert e==1;g*=a;ds.append(a.degree())
  # Independently verify each emitted factor is irreducible (Rabin).
  dd=a.degree();xx=x%a
  assert pow(x,p**dd,a)==xx
  for r in range(2,dd+1):
   if dd%r==0 and all(r%k for k in range(2,int(r**.5)+1)):
    assert a.gcd(pow(x,p**(dd//r),a)-xx).degree()==0
 assert g==f and sorted(ds)==want
 sums={0}
 for deg in ds:sums |= {z+deg for z in sums}
 poss &= sums
 print(f'p={p}, s={sv}: cubic nodal determinant degree 105; exact boundary factor degree 30; remaining factor degrees {sorted(ds)}.')
assert poss=={0,75}
print('Only factor degrees 0 and 75 survive all three good reductions. The one regular cubic orbit consists of 25 unordered complex triples.')
print('Transport of the certified nonzero fourth-clock resultant excludes every fourth distinct site for the full polynomial-residual requirement.')
