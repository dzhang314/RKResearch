from contextlib import redirect_stdout
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from math import prod
from os import environ
from pathlib import Path
from runpy import run_path
from flint import arb_poly as P,arb_mat as M

p=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parents[1]))/"dirk14-thirteen-old-degree-eight-pure-inlet"/"replay.py"
assert sha256(p.with_name("SHA256SUMS").read_bytes()).hexdigest()=="f1253bd8207c6a6b7ff6629dceabab860a2eb7f46e152839743034cf8b3428a0"
for L in p.with_name("SHA256SUMS").read_text().splitlines():
    h,f=L.split(maxsplit=1)
    assert sha256(p.with_name(f).read_bytes()).hexdigest()==h
out=StringIO()
with redirect_stdout(out):
    old=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
prev=old["previous"]
bb,Z,O,Q,nz,check,dot,solve,tr,form,tree=[old[k]for k in ("bb","Z","O","Q","nz","check","dot","solve","tr","form","tree")]
u,lam=prev["u"],prev["lam"]
JJ=[1,-27,225,-825,1485,-1287,429]
Y=P([0,1]);X=1-Y
j=Y*P(JJ)(X); J5=Y*P([-1,20,-120,300,-330,132])(X)
def extract(A,c):
 def apply(f):return [dot(L,f)for L in A]
 def sub(f,g):return [a-b for a,b in zip(f,g,strict=True)]
 def vmul(f,g):return [a*b for a,b in zip(f,g,strict=True)]
 def cp(k):return [b**k for b in c]
 @lru_cache(None)
 def phi(t):
  if not t:return [O]*len(c)
  return [prod(v,start=O)for v in zip(*[apply(phi(s))for s in t],strict=True)]
 F=[]
 for n in range(1,7):
  for t in tree["trees"](n):F.append(sub(phi(t),[bb(Q(n,tree["den"](t)))*b for b in cp(n-1)]))
 assert len(F)==37
 rr,ids,_,_=form(F,k=4);assert rr==4
 F=[F[i]for i in ids[:4]]

 h=sub(apply(cp(2)),[v/3 for v in cp(3)]);d=vmul(cp(3),h);cd=vmul(c,d);c7=cp(7)
 rho=sub(apply(cp(6)),[v/7 for v in cp(7)])
 rho7=sub(apply(cp(7)),[v/8 for v in cp(8)])
 # Literal trees representing A(Cd) and the scalar ninth defect.
 mixed=(((),(),(),(),((),())),); star7=(((),)*7,)
 assert tree["den"](mixed)==216 and tree["den"](star7)==72
 for a,b,w in zip(phi(mixed),phi(star7),apply(cd),strict=True):
  nz0(a-b/3-w)
 for a,x,rr in zip(phi(star7),c,rho7,strict=True):nz0(a-x**8/8-rr)
 return locals()
def cast(t):return bb(t.numerator)/t.denominator
def divide(p,H,sites):
 for ci in sites:check(p(ci))
 v,rr=divmod(p,H)
 for i in rr.coeffs():check(i)
 return v
def first(B):
 A=[[v*lam for v in L]for L in B['A'][:10]];c=[t*lam for t in B['C9']+[u]]
 t=extract(A,c)
 cp,d,F,rho,apply=[t[k]for k in ('cp','d','F','rho','apply')]
 sites=[c[i]for i in (0,7,9)]
 K=tr([cp(i)for i in range(6)]+F);assert form(K)[0]==10;K0=M(K)
 alpha=rho[9]/nz(j(c[9]));eta=apply(d)[9]/nz(j(c[9]));nz(alpha);nz(eta)
 def dec(f):return P(solve(K,f)[:6])
 p6,pd=dec(cp(6)),dec(d)
 H=prod((Y-ci for ci in sites),start=P([1]))
 Nr=[p6.integral()-Y**7*bb('1/7')-j*alpha,pd.integral()-j*eta]
 Qr=[p6-Y**6,pd]
 N=[divide(v,H,sites)for v in Nr];Qb=[divide(v,H,sites)for v in Qr]
 g=N[0]*Qb[1]-N[1]*Qb[0]
 return locals()
def nz0(x):
 assert 0 in x and abs(x).upper()<bb("1e-28"),x
def div(p,H,sites):
 for ci in sites:nz0(p(ci))
 v,rr=divmod(p,H)
 for a in rr.coeffs():nz0(a)
 return v
def sy(p,q):
 m,n=p.degree(),q.degree()
 return M([[p[j-i]if i<=j<=i+m else Z for j in range(m+n)]for i in range(n)]+[[q[j-i]if i<=j<=i+n else Z for j in range(m+n)]for i in range(m)])
def iso(g,low):
 lo,hi=Fraction(low,1000),Fraction(low+1,1000)
 sgn=nz(g(cast(lo)))>0;assert (nz(g(cast(hi)))>0)!=sgn
 for _ in range(167):
  mid=(lo+hi)/2;pos=nz(g(cast(mid)))>0
  if pos==sgn:lo=mid
  else:hi=mid
 assert (nz(g(cast(lo)))>0)!=(nz(g(cast(hi)))>0)
 return cast(lo).union(cast(hi))
def lift(B,D,y):
 k=D['K0'];ns,qs=D['N'],D['Qb'];sigma=ns[0](y)/nz(qs[0](y));nz0(ns[1](y)-sigma*qs[1](y))
 rhs=M([[y**(i+1)/(i+1)-sigma*y**i]for i in range(6)]+[[Z]]*4)
 old=k.transpose().solve(rhs);a=[old[i,0]for i in range(10)]+[sigma]
 c=D['c']+[y];A=D['A']+[a]
 t=extract(A,c);cp,d,F,cd,rho,rho7,apply=[t[k]for k in ('cp','d','F','cd','rho','rho7','apply')]
 # The new coordinate of each low defect would be zero at a clean row.
 K=tr([cp(i)for i in range(7)]+F)
 K0=M(K);assert nz(K0.det())
 def dec(f):
  vec=K0.solve(M([[a]for a in f]));return P([vec[i,0]for i in range(7)])
 sites=[c[i]for i in (0,7,9,10)]
 basis=[J5,j,X*j];ev9=M([[p(x)for p in basis]for x in sites[1:]])
 assert nz(ev9.det())
 def ninth(f):
  u=ev9.solve(M([[f[i]]for i in (7,9,10)]))
  return sum((p*u[i,0]for i,p in enumerate(basis)),start=P())
 alpha,eta=D['alpha'],D['eta']
 for i in (0,7,9,10):
  nz0(rho[i]-alpha*j(c[i]));nz0(apply(d)[i]-eta*j(c[i]))
 H=prod((Y-ci for ci in sites),start=P([1]))
 N=[];Qb=[]
 for f,T,g in [(d,eta*j,P()),(cd,ninth(apply(cd)),P()),(cp(7),Y**8*bb('1/8')+ninth(rho7),Y**7)]:
  p=dec(f); N.append(div(p.integral()+p[6]*alpha*j-T,H,sites));Qb.append(div(p-g,H,sites))
 p=N[0]*Qb[1]-N[1]*Qb[0];q=N[0]*Qb[2]-N[2]*Qb[0]
 assert p.degree()==q.degree()==6;R=sy(p,q).det();nz(R)
 return R, K0.det(),qs[0](y),ev9.det()

# Distinct intervals for every seventh-degree root, not a heuristic clock scan.
LO=(-163,65,128,277,502,782,952)
for tag,B in enumerate(prev['BBS'],1):
 D=first(B);g=D['g'];assert g.degree()==7;nz(g[7]);assert abs(D['K0'].det())>bb('1e-19')
 signs=''
 for lo in LO:
  y=iso(g,lo)
  assert all(abs(y-c)>bb('.03')for c in D['sites'])
  R,detK,den,det9=lift(B,D,y)
  assert abs(den)>bb('.001') and abs(detK)>bb('1e-24') and abs(det9)>bb('2e-7')
  assert bb('1e-65')<abs(R)<bb('1e-42')
  signs+='+'if R>0 else '-'
 assert signs=='--++---'
 print(f'Seed {tag}: all seven real row-11 clocks isolated; unrestricted row-12 sextic-resultant signs {signs}, each absolute value > 1e-65.')
print('The seven intervals of width .001 for physical c11 have lower numerators -163, 65, 128, 277, 502, 782, 952 over 1000.')
print('Both actual size-nine rooted trees (factorials 216 and 72) were replayed; no old continuation in the stated chart, no unrestricted DIRK bound.')
