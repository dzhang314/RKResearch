from contextlib import redirect_stdout
from io import StringIO
from hashlib import sha256
from pathlib import Path
from os import environ
from runpy import run_path
from functools import lru_cache
from math import prod
from flint import arb_mat as M,arb_poly as P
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
for tag,bank in enumerate(prev['BBS'],1):
 m=src['model'](bank);A,c,h,t,S,omit,tau=[m[k]for k in ('A','c','h','t','Sinv','omit','tau')]
 s=c[7];check(c[6]-s);assert all(abs(v-w).lower()>bb(".001") for i,v in enumerate(c[:7]) for w in c[:i]);assert all(abs(tau-w).lower()>bb(".001") for w in c);B=Y**2*(Y-s)**2;F=[h,[v*a for v,a in zip(c,h)],[v*v*a for v,a in zip(c,h)],t]
 K=M(tr([[v**k for v in c]for k in range(4)]+F));nz(K.det())
 def dec(f):
  q=K.solve(M([[v]for v in f]));return P([q[k,0]for k in range(4)])
 W=[Y**k-dec([v**k for v in c])for k in (4,5)]
 ps=[]
 for a in W:
  n,r=divmod(a.integral(),B)
  for t0 in r.coeffs():check(t0)
  ps.append(n)
 assert [a.degree() for a in ps]==[1,2]
 L,Q2=ps
 g=L*Q2.derivative()-Q2*L.derivative()
 assert g.degree()==2;disc=g[1]**2-4*g[0]*g[2];assert bb('-.00005804')<disc<bb('-.00005802')
 pp,rr=m['gates'](True)
 raw=c[1:7];assert all(abs(m["spe"](v)).lower()>bb("1e-12") for v in raw)
 for j in range(1,7):check(m["spe"](c[j])-h[j]);check(m["pr"](c[j])*h[j]-(c[j]-tau)*t[j])
 HH=prod((Y-v for v in raw),start=P([1]));den=(Y-tau)*HH**2
 for z in raw:
  for i in range(3):
   for k in range(i):
    for j in range(3):
     for l in range(j):
      check(rr[i][j](z)*rr[k][l](z)-rr[k][j](z)*rr[i][l](z))
  check(pp(z));check(pp.derivative()(z))
 check(pp(tau));assert pp.degree()==14
 f,r=divmod(pp,den)
 for k in r.coeffs():check(k)
 assert f.degree()==1
 z=-f[0]/nz(f[1])
 assert bb('.56433963')<z<bb('.56433964')
 print(f'Seed {tag}: clean Wronskian quadratic has negative discriminant; six distinct doubled roots and the exceptional factor divide the degree-14 determinant.')
 assert all(abs(z-v).lower()>bb('.001')for v in c+[tau])
 H=m['spe'](z);T=m['pr'](z)*H/nz(z-tau)
 v=[[p(z)for p in L]for L in rr]
 pair=max([(0,1),(0,2),(1,2)],key=lambda p:abs(M([[v[i][0],v[i][1]]for i in p]).det()).lower())
 G=M([[v[i][0],v[i][1]]for i in pair]);assert pair==(0,1) and abs(G.det()).lower()>bb('2e-9')
 g0=G.solve(M([[-v[i][2]]for i in pair]));sigma,theta=g0[0,0],g0[1,0]
 for ri in v:check(ri[0]*sigma+ri[1]*theta+ri[2])
 a,b,d,old=[m[k]for k in ('a','b','d','old')]
 rhs=[z-sigma,z*z/2-sigma*z,z**3/3+H-sigma*z*z,z**4/4+(b[0]+b[1]*z)*H-sigma*z**3,
      z**5/5+T-sigma*z**4,(a[0]+a[1]*z-sigma)*H,(d[0]+d[1]*z+d[2]*z*z-z*sigma)*H+d[3]*T]
 q=[dot(L,[u-theta*k[omit]for u,k in zip(rhs,old)])for L in S];row=q[:omit]+[theta]+q[omit:]+[sigma]
 check(sum(row,Z)-z);A=A+[row];cc=c+[z]
 @lru_cache(None)
 def phi(t0):
  if not t0:return [O]*9
  return [prod(r,start=O)for r in zip(*([dot(L,phi(u))for L in A]for u in t0),strict=True)]
 cols=[H,z*H,z*z*H,T,z**3*H];count=0
 for n in range(1,8):
  for t0 in tree['trees'](n):
   df=[v-bb(Q(n,tree['den'](t0)))*x**(n-1)for v,x in zip(phi(t0),cc)]
   cf=m['h6'if n<=6 else 'h7'](df[:8]);check(df[8]-dot(cols,cf));count+=1
 assert count==85
 F9=[a+[x]for a,x in zip(F,cols[:4])]; K9=M(tr([[v**k for v in cc]for k in range(5)]+F9))
 assert bb('-.0403100')<sigma<bb('-.0403099') and abs(K9.det()).lower()>bb('3e-19') and abs(H).lower()>bb('.003') and abs(T).lower()>bb('.003')
 print('Third nonaliased row: clock (.56433963,.56433964), diagonal (-.0403100,-.0403099), nonzero cubic defect, full degree-four decoder; 85 actual profiles through size seven.')
