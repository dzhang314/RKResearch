from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from os import environ
from runpy import run_path
from hashlib import sha256
from functools import lru_cache
from math import prod
from flint import arb_poly as P,arb_mat as M
import sympy as S

R=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parents[1]))
path=R/'dirk14-degree-nine-five-parameter-ninth-row'
assert sha256((path/'SHA256SUMS').read_bytes()).hexdigest()=='02c2bc215cdda997208c8ce84882af40b5e28b7f3e9db4af75af91b393eea1bd'
for line in (path/'SHA256SUMS').read_text().splitlines():
 h,f=line.split(maxsplit=1);assert sha256((path/f).read_bytes()).hexdigest()==h
buf=StringIO()
with redirect_stdout(buf):src=run_path(str(path/'replay.py'))
assert buf.getvalue()==(path/'expected.txt').read_text()
prev,bb,Z,O,tree,Q,dot,nz,tr,check=[src[k]for k in ('prev','bb','Z','O','tree','Q','dot','nz','tr','check')]
Y=P([0,1])
u,v,bu,bv,du,dv=S.symbols('u v bu bv du dv')
H=S.Matrix([[u**k for k in range(4)],
            [du*u**k+(bu*k*u**(k-1)if k else 0)for k in range(4)],
            [v**k for k in range(4)],
            [dv*v**k+(bv*k*v**(k-1)if k else 0)for k in range(4)]])
assert S.factor(H.det()-bu*bv*(v-u)**4)==0
print('Exact Hermite determinant on cubics: B(u) B(v) (v-u)^4, independently of both B derivatives.')
for i,bank in enumerate(prev['BBS'],1):
 model=src['model'](bank);A,c,h,t=[model[k]for k in ('A','c','h','t')]
 s=c[7];assert s>bb('.60');check(c[0])
 d=[v**3*b for v,b in zip(c,h)]
 F=[h,[y*a for y,a in zip(c,h)],[y*y*a for y,a in zip(c,h)],t]
 K=M(tr([[x**k for x in c]for k in range(4)]+F));nz(K.det())
 def dec(vec):
  q=K.solve(M([[b]for b in vec]));return P([q[k,0]for k in range(4)])
 pd=dec(d);nz(pd[3]);W=[pd]+[Y**k-dec([x**k for x in c])for k in (4,5,6)]
 B=Y**2*(Y-s)**2;CC=[]
 for p in W:
  check(p(Z));check(p(s));check(p.integral()(s))
  f,remain=divmod(p.integral(),B)
  assert f.degree()<=3
  for x in remain.coeffs():check(x)
  for x in ((B*f).derivative()-p).coeffs():check(x)
  CC.append([f[k]for k in range(4)])
 nz(M(CC).det())
 @lru_cache(None)
 def phi(t):
  if not t:return [O]*8
  return [prod(r,start=O)for r in zip(*([dot(L,phi(s))for L in A]for s in t),strict=True)]
 count=0
 for n in range(1,9):
  for t0 in tree['trees'](n):
   f=phi(t0)
   for k in (0,7):check(f[k]-bb(Q(n,tree['den'](t0)))*c[k]**(n-1))
   count+=1
 assert count==200
 assert abs(K.det())>bb('2e-15') and abs(pd[3])>bb('.00016') and 0 not in M(CC).det()
 print(f'Seed {i}: actual cubic/F6 decomposition, four independent polynomial primitives, and all 200 size-through-eight anchor trees verified.')
print('If the extra seventh-order defect were present, the two subsequent measured residual rows would have rank at most one, not two.')
