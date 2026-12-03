from pathlib import Path
from os import environ
from runpy import run_path
from hashlib import sha256
from io import StringIO
from contextlib import redirect_stdout
from itertools import combinations
from math import prod
from flint import arb_poly as P,arb_mat as M,arb
from functools import lru_cache
src=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parents[1]))/'dirk14-thirteen-old-degree-eight-pure-inlet'
assert sha256((src/'SHA256SUMS').read_bytes()).hexdigest()=='f1253bd8207c6a6b7ff6629dceabab860a2eb7f46e152839743034cf8b3428a0'
for line in (src/'SHA256SUMS').read_text().splitlines():
 h,f=line.split(maxsplit=1);assert sha256((src/f).read_bytes()).hexdigest()==h
buf=StringIO()
with redirect_stdout(buf):D0=run_path(str(src/'replay.py'))
assert buf.getvalue()==(src/'expected.txt').read_text()
prev=D0['previous'];bb,Z,O,Q,dot,nz,tree,tr,form=[D0[k]for k in ('bb','Z','O','Q','dot','nz','tree','tr','form')]
Y=P([0,1])
def msm(v,w):return sum((x*y for x,y in zip(v,w,strict=True)),start=P())
def matvec(Mm,vec):return [msm(t,vec)for t in Mm]
def scale(f,k):return [t*k for t in f]
def check(t):assert 0 in t and abs(t).upper()<bb('1e-37'),t
def basis(cols):
 A=tr(cols);n=len(cols)
 use=max(combinations(range(len(A)),n),key=lambda ix:abs(M([A[i]for i in ix]).det()).lower())
 piv=M([A[i]for i in use]);nz(piv.det())
 def de(v):
  cf=piv.solve(M([[v[i]]for i in use])).tolist();vv=[c[0]for c in cf]
  for r,a in zip(A,v):check(dot(r,vv)-a)
  return vv
 return de,piv.det()
def model(B):
 l=prev['lam'];c=[a*l for a in B['C8']];A=[[b*l for b in row[:8]]for row in B['A'][:8]];cp=lambda k:[v**k for v in c];apply=lambda f:[dot(L,f)for L in A]
 rho=lambda k:[b-v/(k+1)for b,v in zip(apply(cp(k)),cp(k+1))]
 h=rho(2);t=rho(4);ch=[v*w for v,w in zip(c,h)];c2h=[v*w for v,w in zip(c,ch)];c3h=[v*w for v,w in zip(c,c2h)];ct=[p*b for p,b in zip(c,t)]
 for a in rho(1):check(a)
 h5,hi=basis([h,ch]);h6,h6i=basis([h,ch,c2h,t]);h7,h7i=basis([h,ch,c2h,t,c3h])
 b=h5(rho(3));a=h5(apply(h));d=h6(apply(ch));beta=h7(ct)
 old=[cp(k)for k in range(5)]+[h,ch]
 # Matrix of seven independent moments of the first eight row entries; one component free.
 omit=max(range(8),key=lambda i:abs(M([L[:i]+L[i+1:]for L in old]).det()).lower())
 use=[j for j in range(8)if j!=omit];S=M([[L[j]for j in use]for L in old]);nz(S.det())
 Sinv=S.inv().tolist()
 eta=[h7(f)for f in (apply(c2h),apply(t),rho(5))]
 spe=P([16,-120,240,-140])(P([Z,O/l]))*(B['mu']*l**3)
 for y,hh in zip(c,h):check(hh*hh-spe(y)*hh)
 tau=beta[3];pr=P(beta[:3]+[beta[4]])
 def gates(typed):
  # Elementary homogeneous columns are multiplied through by T's sole denominator M(y).
  H=spe if typed else P();D=Y-tau if typed else P([1]);T=pr*H if typed else P()
  def eq(co):return P(co[:3]+[co[4]])*H*D+T*co[3]
  T0=[Y*D,Y**2*(O/2)*D,(Y**3*(O/3)+H)*D,(Y**4*(O/4)+H*P(b))*D,
      Y**5*(O/5)*D+T,H*P(a)*D,H*P(d[:3])*D+T*d[3]]
  T1=[D,Y*D,Y**2*D,Y**3*D,Y**4*D,H*D,Y*H*D]
  def col(rhs,om):
   z=matvec(Sinv,[f-old[i][omit]*om for i,f in enumerate(rhs)])
   return z[:omit]+[om]+z[omit:]
  const=col(T0,P());sg=col([-v for v in T1],P());th=col([P()]*7,D)
  rr=[]
  for i,(g,own,scl)in enumerate([(c2h,Y**2*H*D,P()),(t,T,P()),(cp(5),Y**5*D,Y**6*(O/6)*D)]):
   rr.append([msm(g,sg)+own,msm(g,th),msm(g,const)-eq(eta[i])-scl])
  def det3(A):
   a,b,c=A
   return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
  poly=det3(rr)
  return poly,rr
 return locals()

def fiber(D,B):
 g=D['tau'];pr=D['pr'];S=D['Sinv'];z=D['omit'];old=D['old'];a,b,d,eta=[D[k]for k in ('a','b','d','eta')];P3=D['spe']
 c=D['c']; t=D['t']; c2h=D['c2h']; cp=D['cp'];rY=B['C9'][8]*prev['lam'];aO=[v*prev['lam']for v in B['A'][8][:9]]
 N=list(range(8));R=sum(aO,Z);origH=dot(aO,[x*x for x in c+[rY]])-rY**3/3;origT=dot(aO,[x**4 for x in c+[rY]])-rY**5/5
 assert pr(g)>bb('.57') and abs(P3(rY))>bb('.31') and abs(origH).upper()<bb('1e-60') and origT>bb('3.9e-5')
 check(g-rY);nz(D['S'].det());assert z==5
 def apply0(T,sg,theta,want=False):
  H=Z
  rhs=[g-sg,g*g/2-sg*g,g**3/3+H-sg*g**2,g**4/4+dot([O,g],b)*H-sg*g**3,
       g**5/5+T-sg*g**4,(dot(a,[O,g])-sg)*H,dot(d[:3],[O,g,g*g])*H+d[3]*T-sg*g*H]
  vals=[dot(row,[x-y[z]*theta for x,y in zip(rhs,old)])for row in S]
  row=vals[:z]+[theta]+vals[z:]
  if want:return row+[sg]
  return [dot(row,k)+sg*v-cc-T*e[3]for k,v,cc,e in zip((c2h,t,cp(5)),(g*g*H,T,g**5),(Z,Z,g**6/6),eta)]
 cc=apply0(Z,Z,Z)
 def subc(out):return [b-a for a,b in zip(cc,out)]
 s0=subc(apply0(Z,O,Z));th=subc(apply0(Z,Z,O));t0=subc(apply0(O,Z,Z))
 N=M([[s0[i],th[i]]for i in (0,2)]);assert abs(N.det())>bb('6e-6')
 sg,th0=[-k[0]for k in N.solve(M([[cc[i]]for i in (0,2)])).tolist()]
 sg1,th1=[-k[0]for k in N.solve(M([[t0[i]]for i in (0,2)])).tolist()]
 q=P([cc[1]+s0[1]*sg+th[1]*th0,t0[1]+s0[1]*sg1+th[1]*th1+sg,sg1]);disc=q[1]**2-4*q[0]*q[2];assert bb('.067')<disc<bb('.069') and bb('63')<q[2]<bb('64')
 Troots=[(-q[1]+i*disc.sqrt())/(2*q[2])for i in(-1,1)]
 for k in Troots:
  ss=sg+sg1*k;theta=th0+th1*k
  for e in apply0(k,ss,theta):check(e)
  row=apply0(k,ss,theta,True);c9=c+[g];A=D['A']+[row]
  @lru_cache(None)
  def phi(t):
   if not t:return [O]*9
   return [prod(r,start=O)for r in zip(*([dot(L,phi(v))for L in A]for v in t),strict=True)]
  V=[Z,Z,Z,k,Z] # H=0, rho4=k. Basis h,Ch,C2h,rho4,C3h gives these exact new entries.
  count=0
  for n in range(1,8):
   for t0 in tree['trees'](n):
    df=[a-bb(Q(n,tree['den'](t0)))*t**(n-1)for a,t in zip(phi(t0),c9)]
    cf=D['h6'if n<=6 else 'h7'](df[:8]);check(df[8]-dot(V,cf));count+=1
  assert count==85
  hh=D['h']+[Z];r4=D['t']+[k];cc=c9
  K9=M(tr([[v**j for v in cc]for j in range(5)]+[hh,[v*w for v,w in zip(cc,hh)],[v*v*w for v,w in zip(cc,hh)],r4]))
  assert abs(K9.det())>bb('6e-17');check(sum(row,Z)-g)
  if ss>0:
   assert bb('.20882')<ss<bb('.20883') and bb('.00413')<k<bb('.00416')
  else:
   assert bb('-.05194')<ss<bb('-.05193') and bb('.000039')<k<bb('.000041')
   for rr,oo in zip(row,aO):check(rr-oo)
 return
for index,B in enumerate(prev['BBS'],1):
 D=model(B);gates=D['gates']
 g0,_=gates(False);g1,_=gates(True);assert g0.degree()==10 and g1.degree()==14
 assert abs(g0[10])>bb('1e-6') and abs(g1[14])>bb('.34')
 check(g1(D['tau']))
 fiber(D,B)
 print(f'Seed {index}: 7-by-7 free-pilot pivot; degree-10/14 nonzero compatibility polynomials; at most 24 rank-five physical clocks.')
 print('Exceptional clock: exactly two real pilots, each 85 original shapes checked. Diagonals (-.05194,-.05193) and (.20882,.20883); both full degree-four decoders.')
