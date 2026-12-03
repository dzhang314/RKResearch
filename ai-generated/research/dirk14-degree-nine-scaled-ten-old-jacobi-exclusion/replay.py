from contextlib import redirect_stdout
from io import StringIO
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from os import environ
from fractions import Fraction
from math import prod

here=Path(__file__).resolve().parents[1]
loc=here/'dirk14-degree-nine-ten-old-jacobi-exclusion'
if not loc.is_dir():loc=Path(environ['RK_RESEARCH_DIR'])/'dirk14-degree-nine-ten-old-jacobi-exclusion'
assert sha256((loc/'SHA256SUMS').read_bytes()).hexdigest()=='08a0fe2a2bcd6c8460f22950a08c05e5842a570816784a2b016ec96b9ae82fc4'
for line in (loc/'SHA256SUMS').read_text().splitlines():
 h,f=line.split(maxsplit=1);assert sha256((loc/f).read_bytes()).hexdigest()==h
buf=StringIO()
with redirect_stdout(buf):R0=run_path(str(loc/'replay.py'))
assert buf.getvalue()==(loc/'expected.txt').read_text()
Y,X,j,J5,M,P,tr,form,solve,bb,nz,divide,sy,iso,extract,prev,u,Z=[R0[k]for k in ('Y','X','j','J5','M','P','tr','form','solve','bb','nz','divide','sy','iso','extract','prev','u','Z')]
def nz0(x):assert 0 in x
def first(B,L):
 lam=L
 A=[[v*lam for v in L]for L in B['A'][:10]];c=[t*lam for t in B['C9']+[u]]
 t=extract(A,c)
 cp,d,F,rho,apply=[t[k]for k in ('cp','d','F','rho','apply')]
 sites=[c[i]for i in (0,7,9)]
 K=tr([cp(i)for i in range(6)]+F);assert form(K)[0]==10;K0=M(K)
 alpha=rho[9]/j(c[9]);eta=apply(d)[9]/j(c[9]);nz(alpha);nz(eta)
 def dec(f):return P(solve(K,f)[:6])
 p6,pd=dec(cp(6)),dec(d)
 H=prod((Y-ci for ci in sites),start=P([1]))
 Nr=[p6.integral()-Y**7*bb('1/7')-j*alpha,pd.integral()-j*eta]
 Qr=[p6-Y**6,pd]
 N=[divide(v,H,sites)for v in Nr];Qb=[divide(v,H,sites)for v in Qr]
 g=N[0]*Qb[1]-N[1]*Qb[0]
 return locals()

def lift(B,D,z):
 ns,qs=D['N'],D['Qb'];sigma=ns[0](z)/nz(qs[0](z));nz0(ns[1](z)-sigma*qs[1](z))
 base=D['t'];c=D['c'];cp,d,cd,rho7,apply=[base[k]for k in ('cp','d','cd','rho7','apply')]
 alpha,eta=D['alpha'],D['eta']
 sites=D['sites']+[z]; K0=D['K0']
 # Exact adjoining of a scalar degree-six column to the old degree-five decoder:
 wedge=Y**6-D['p6'];guard=nz(wedge(z))
 def p5(f):
  vec=K0.solve(M([[a]for a in f]));return P([vec[i,0]for i in range(6)])
 def p6(f,fz):
  p=p5(f)
  return p+(fz-p(z))/guard*wedge
 def az(f,fz):
  p=p5(f)
  return p.integral()(z)+sigma*(fz-p(z))
 for f,fz,T in [(d,Z,eta*j(z)),(cp(6),z**6,z**7/7+alpha*j(z))]:
  nz0(az(f,fz)-T)
 def ninth(w,wz):
  # The first proper old site is a J6 zero, not a near-zero numerical pivot.
  a=w[7]/nz(J5(c[7]))
  Y10=nz(j(c[9]));Y11=nz(j(z))
  u=(w[9]-a*J5(c[9]))/Y10;v=(wz-a*J5(z))/Y11
  slope=(v-u)/nz(z-c[9])
  return a*J5+j*(P([u])-c[9]*slope+Y*slope)
 def divsel(p):
  # All roots are known a priori. Divide via the end with smaller recurrence growth.
  for v in sorted(sites,key=lambda v:abs(v).upper()):
   nz0(p(v))
   if abs(v)>1:
    cc=[-p[0]/v]
    for k in range(1,p.degree()):cc.append((cc[-1]-p[k])/v)
    nz0(cc[-1]-p[p.degree()]);p=P(cc)
   else:
    p,rr=divmod(p,Y-v)
    for a in rr.coeffs():nz0(a)
  return p
 N=[];Qb=[]
 for f,g,T in [(d,P(),eta*j),(cd,P(),ninth(apply(cd),az(cd,Z))),(cp(7),Y**7,Y**8*bb('1/8')+ninth(rho7,az(cp(7),z**7)-z**8/8))]:
  p=p6(f,g(z))
  N.append(divsel(p.integral()+p[6]*alpha*j-T));Qb.append(divsel(p-g))
 p=N[0]*Qb[1]-N[1]*Qb[0];q=N[0]*Qb[2]-N[2]*Qb[0]
 assert p.degree()==q.degree()==6;R=sy(p,q).det();nz(R)
 return R, guard,qs[0](z),j(z)
lower=((-252,63,511),(-215,63,575,657,935),(-163,65,128,277,502,782,952),(-107,65,94,318,644,713,971),(-55,41,145,824,2303),(-582802,-65,-18,23,258))
def sturm(g):
 seq=[g,g.derivative()]
 while seq[-1].degree():
  q,r=divmod(seq[-2],seq[-1]);assert r.degree()==seq[-1].degree()-1
  nz(r[r.degree()]);seq.append(-r)
 def var(s): return sum(x!=y for x,y in zip(s,s[1:]))
 pos=[nz(p[p.degree()])>0 for p in seq]
 neg=[(p[p.degree()] * (-1)**(p.degree()))>0 for p in seq]
 return var(neg)-var(pos)

expect=('-+-','+---+','--++---','++-+-+-','-+-++','++---')
for tag,B in enumerate(prev['BBS'],1):
 signs=[]
 for idx,knot in enumerate(prev['RR']):
  D=first(B,1-knot);g=D['g'];assert g.degree()==7;nz(g[7]);assert sturm(g)==len(lower[idx])
  assert 0 in j(D['c'][7]);nz(j(D['c'][9]));nz(D['t']['rho'][9])
  sign=''
  for lo in lower[idx]:
   y=iso(g,lo)
   assert all(0 not in y-v for v in D['sites'])
   R,guard,den,j11=lift(B,D,y)
   assert abs(guard)>bb('1e-11') and abs(den)>bb('1e-7') and abs(j11)>bb('.0001')
   assert abs(R)>bb('1e-185');sign+='+'if R>0 else '-'
  assert sign==expect[idx];signs.append(sign)
 print(f"Seed {tag}: six Jacobi dilations; Sturm counts 3,5,7,7,5,5; resultant signs {', '.join(signs)}.")
print("All 64 real candidate row-11 clocks excluded at row 12, including the c11<-582 branch; absolute resultant > 1e-185 in every case.")
