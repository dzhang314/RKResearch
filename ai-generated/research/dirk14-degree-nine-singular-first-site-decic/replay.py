from contextlib import redirect_stdout
from io import StringIO
from os import environ
from pathlib import Path
from runpy import run_path
from hashlib import sha256
from flint import arb_poly as P
import sympy as S
here=Path(__file__).resolve().parent;root=Path(environ.get('RK_RESEARCH_DIR',here.parent));p=root/'dirk14-degree-nine-regular-geometry-complete-cap'
assert sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='532e416fc1f7e6ecbc7349e7caf5d2e599a89d980485f7a5d8e155912ec21519'
for line in (p/'SHA256SUMS').read_text().splitlines():
 h,f=line.split(maxsplit=1);assert sha256((p/f).read_bytes()).hexdigest()==h
buf=StringIO()
with redirect_stdout(buf):A=run_path(str(p/'replay.py'))
assert buf.getvalue()==(p/'expected.txt').read_text()
D=run_path(str(here/'derive.py'));u,s,f=[D[k]for k in ('u','ss','decic')]
old=A['old']['d'];bb,O,Z=old['bb'],old['O'],old['Z']
# Outward Sturm signs independently certify the real counts, including far
# outside [0,1]. Disjoint sign-changing rational brackets exhibit every root.
brackets=[
 [(-65814,-65813),('-.553','-.552'),('.49999','.50000'),('1.332','1.333')],
 [('.262','.263'),('.475','.476'),('.499','.500'),('.654','.655'),('1.410','1.411'),('25.743','25.744')],
 [('.179','.180'),('.281','.282'),('.492','.493'),('1.402','1.403')],
 [('.112','.113'),('.608','.609'),('1.294','1.295'),('1.559','1.560')],
 [('.084','.085'),('.252','.253'),('.451','.452'),('1.171','1.172')],
 [('.070','.071'),('.247','.248'),('.263','.264'),('.595','.596'),('.719','.720'),('.828','.829')]]
def sign(x):
 assert x>0 or x<0,x
 return 1 if x>0 else -1
def variations(a):return sum(y!=z for y,z in zip(a,a[1:]))
for i,(scale,ints)in enumerate(zip(old['prev']['RR'],brackets),1):
 pp=S.Poly(f,u);coeff=[]
 for k in range(11):
  q=S.Poly(pp.nth(k),s)
  coeff.append(sum((bb(int(v))*scale**m for(m,),v in q.terms()),Z))
 p=P(coeff);assert p.degree()==10;st=[p,p.derivative()]
 while st[-1].degree()>0:
  nr=-divmod(st[-2],st[-1])[1];assert nr.degree()==st[-1].degree()-1 and sign(nr[nr.degree()]);st.append(nr)
 vi=[sign(t[t.degree()])for t in st]
 n=variations([a*(-1)**b.degree()for a,b in zip(vi,st)])-variations(vi)
 assert n==len(ints);right=None
 for l,h in ints:
  l,h=bb(l),bb(h);assert l<h and (right is None or right<l);assert sign(p(l))*sign(p(h))==-1;right=h
 print(f'Jacobi scale {i}: complete real decic count {n} by Sturm, with {n} disjoint rational sign brackets.')
print('Thus at most 28 real scale/first-site pairs across all six scales; no existence asserted for an attached tableau at every candidate.')
