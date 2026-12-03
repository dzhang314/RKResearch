from contextlib import redirect_stdout
from io import StringIO
from os import environ
from pathlib import Path
from runpy import run_path
from hashlib import sha256
from math import prod
from flint import arb_mat as M,arb_poly as P
root=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parents[1]))
p=root/'dirk14-degree-nine-twelve-real-rows-all-ninth-traces'
assert sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='52174d461d2a8008ea8194f8819f180185eeb3424ccfd5428f77d87248aed80e'
for line in (p/'SHA256SUMS').read_text().splitlines():
 h,f=line.split(maxsplit=1);assert sha256((p/f).read_bytes()).hexdigest()==h
buf=StringIO()
with redirect_stdout(buf):d=run_path(str(p/'replay.py'))
assert buf.getvalue()==(p/'expected.txt').read_text()
s,box,j,h,nz,bb,O,Z,sol,small=[d[k]for k in ('s','box','jp','hp','nz','bb','O','Z','sol','small')]
def cap(box):
 x=P([0,1]);N=prod((x-z for z in box),start=P([1]));H=x*(x-s)*N
 old=[s]+box[:2];V=[h,j,x*j];K=M([[f(z) for f in V]for z in old]);nz(K.det());E=[]
 for k in range(3):
  p=(H*x**k).integral();w=sol(K,[p(z)for z in old])
  q=p-sum((f*y for f,y in zip(V,w,strict=True)),P())
  for z in [Z,s]+box:small(q(z))
  g,rest=divmod(q,H)
  for v in rest.coeffs():small(v)
  E.append(g)
 v=E[1]-x*E[0];w=E[2]-x*x*E[0]
 m,n=v.degree(),w.degree()
 K=M([[v[j-i]if 0<=j-i<=m else Z for j in range(m+n)]for i in range(n)]+[[w[j-i]if 0<=j-i<=n else Z for j in range(m+n)]for i in range(m)])
 res=K.det();nz(res)
 return m,n,res
m,n,res=cap(box)
# Rank of the two reconstructed order-eight shapes in the original 12 rows.
A=d['A'];f=d['apply'];c=d['c'];beta=d['beta'];dot=d['dot'];g3=d['G'][3];sigma=d['sigma'];F=d['F'];xr=d['Y']
D=dot(beta,[x*y for x,y in zip(c,d['d7'])]);nz(D)
U=[y/D for y in d['d7']];AU=f(U);m7=dot(beta,[b**7 for b in c])
eta=AU[9]/j(box[0]);kap=(d['rho6'][9]-m7*AU[9])/j(box[0])
G=d['G'];ka=G[1]+G[2]/7+sigma*F(xr**6)-F(xr**7)/7
delta=ka*eta-g3*kap;nz(delta)
assert m==4 and n==5 and bb('4.47e-8')<res<bb('4.48e-8') and bb('-.0288')<delta<bb('-.0287')
print('Attained twelve-row donor: generic determinant in (-.0288,-.0287); necessary fourth-clock quartic and quintic have resultant in (4.47e-8,4.48e-8).')

from flint import arb
geo=d['geometry'];orig=d['pos'];radius=bb('1e-53')
seeds=[['0.050590257518906', '0.155705256220038', '0.530357455917117'], ['0.114836213231721', '0.344817153560987', '0.813041160993129'], ['0.068381903509573', '0.215096730383127', '0.408469934576929'], ['0.216922629170975', '0.339198179906889', '0.510508889000724'], ['0.701917745631566', '0.846803507392494', '0.939834573512922'], ['0.058594628853318', '0.186830126471564', '0.364207549202925'], ['0.181104767723715', '0.795039019068721', '0.935785095041151'], ['0.107465406352997', '0.330433660417259', '0.852506012290103']]
with_centers=[]
for i,seed in enumerate(seeds,1):
 pos=[bb(z)for z in seed]
 for _ in range(8):
  f,J=geo(pos);off=J.solve(f);pos=[(x-off[i,0]).mid()for i,x in enumerate(pos)]
 bx=[x+arb(0,radius.upper())for x in pos]
 f,J=geo(pos);_,JB=geo(bx);Y0=J.inv();t0=Y0*f
 B=d['II']-Y0*JB;L=max(sum((abs(B[i,j]).upper()for j in range(3)),Z)for i in range(3));d0=max(abs(v[0]).upper()for v in t0.tolist())
 assert d0+L*radius<radius and L<bb('1e-15')
 assert all(abs(j(z)).lower()>bb('1e-10')for z in bx)
 assert all(max(abs(x-y).lower() for x,y in zip(pos,ow,strict=True))>bb('.001')for ow in with_centers+[orig])
 assert min(abs(i-j).lower() for k,i in enumerate([Z,s]+bx)for j in ([Z,s]+bx)[:k])>bb('.001')
 m,n,num=cap(bx);assert (m,n)==(4,5)
 assert abs(num).lower()>bb('3e-15')
 print(f'Extra cubic {i}: isolated real geometric prefix; nonzero quartic-quintic resultant, absolute value greater than 3e-15.')
 with_centers.append(pos)
