from contextlib import redirect_stdout
from io import StringIO
from os import environ
from pathlib import Path
from runpy import run_path
from hashlib import sha256
from math import prod
from flint import arb_mat as M, arb_poly as AP
import sympy as SP
R=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parents[1]))
p=R/'dirk14-degree-nine-four-measured-ninth-conditions'
assert sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='ae9a1592925b32dd9490160dea12aadec577d32ccc0b69dc41d3c2ed8d7796b3'
for line in (p/'SHA256SUMS').read_text().splitlines():
 h,f=line.split(maxsplit=1);assert sha256((p/f).read_bytes()).hexdigest()==h
buf=StringIO()
with redirect_stdout(buf):d=run_path(str(p/'replay.py'))
assert buf.getvalue()==(p/'expected.txt').read_text()
prev,bb,Z,O,Q,dot,nz,tr,tree,V=[d[k] for k in ('prev','bb','Z','O','Q','dot','nz','tr','tree','V')]
# Primitive stability on the Jacobi shape space. This is an exact polynomial identity.
yy=SP.symbols("y");jy=yy*(1-27*(1-yy)+225*(1-yy)**2-825*(1-yy)**3+1485*(1-yy)**4-1287*(1-yy)**5+429*(1-yy)**6)
ky=yy*(-1+20*(1-yy)-120*(1-yy)**2+300*(1-yy)**3-330*(1-yy)**4+132*(1-yy)**5)
assert SP.expand(56*SP.integrate(jy,(yy,0,yy))-3*ky+3*jy-7*yy*jy)==0
banks=prev['BBS'];lam=prev['lam'];scale=1/lam
first=d['extract'](banks[0]);box,_,_=d['certificate'](first);original=d['physical'](first,box)['A']
# Retain ALL new-to-new taps and the same abscissae, not just the three diagonals.
T=[[a/lam for a in L[9:]] for L in original[9:]]
ys=[a/lam for a in box]
oldcounts=[]
def small(t):
 assert 0 in t and abs(t).upper()<bb('1e-16'),t
def colsolve(K,g):return [v[0] for v in K.solve(M([[x]for x in g])).tolist()]
def mix(a,b,s):return [x+s*y for x,y in zip(a,b,strict=True)]
for tag,B in enumerate(banks,1):
 b0=d['extract'](B)
 c=[a/lam for a in b0['c']]+ys;A=[[a/lam for a in row]for row in b0['A']]
 # Unscale the *original* defects using their actual rooted grades.
 FB=[[v/(lam**(n-1)) for v in f]for (n,t),f in zip(b0['tf'],b0['F'],strict=True)]
 K0=M([[v**j for v in c[:9]]for j in range(5)]+FB);nz(K0.det())
 for i,row in enumerate(T):
  y=ys[i];rhs=[y**(k+1)/(k+1)-dot(row,[v**k for v in ys[:i+1]])for k in range(5)]
  A.append(colsolve(K0,rhs+[Z]*4)+row)
 cp=lambda k:[a**k for a in c]
 apply=lambda f:[dot(row,f)for row in A]
 e0=[O]+[Z]*8;e8=[Z]*7+[O,Z];beta=B['ww']+[Z,Z];betaC=[a*b for a,b in zip(c[:9],beta)]
 alpha,rr,sigma=prev['alpha'],prev['r'],A[8][8];vv=B['vv']
 nu=[-w/nz(x-rr)for x,w in zip(c[:7],beta[:7])]+[Z,1/vv]
 D=[e0,e8,beta,betaC,nu];detc=lambda f:[dot(w,f[:9])for w in D]
 powD=[detc(cp(k))for k in range(9)]
 K=M(tr(powD[:5]));nz(K.det())
 m=[a[2]for a in powD];F=[a[4]for a in powD]
 def scalarF(k):return alpha*rr**k-sum((rr**j*m[k-1-j]for j in range(k)),Z)
 for k in range(9):small(F[k]-scalarF(k))
 G=colsolve(M([f[:4]for f in powD[:4]]),[F[k+1]/(k+1)-sigma*F[k]for k in range(4)])
 # Ninth-row identity on all nine physical columns.
 for k in range(9):
  e=[O if j==k else Z for j in range(12)]
  small(dot(nu,apply(e)[:9])-dot(G,detc(e)[:4])-sigma*dot(nu,e[:9]))
 # The two adjoint identities are required on the seven seed rows only.
 for k in range(7):
  left=sum((beta[i]*A[i][k] for i in range(k,7)),Z);right=sum((betaC[i]*A[i][k] for i in range(k,7)),Z)
  small(left-beta[k]*(1-c[k]));small(right-beta[k]*(1-c[k]**2)/2)
 h=mix(apply(cp(2)),cp(3),-O/3);dv=[x**3*y for x,y in zip(c,h)]
 d1=nz(dot(betaC,dv[:9]));d2=dot(betaC,[x*y for x,y in zip(c,dv)])
 U=[x/d1 for x in dv];D2=d2/d1
 S=mix([x*y for x,y in zip(c,U)],U,-D2)
 AU=apply(U);rho=mix(apply(cp(6)),cp(7),-O/7)
 six=mix(cp(6),U,-m[7]);seven=mix(mix(cp(7),S,-m[7]),U,-m[8])
 aa=mix(rho,AU,-m[7]);ab,abc=detc(aa)[2:4];H=mix(mix(aa,S,-ab),U,-abc)
 E=mix(mix(AU,S,O),U,D2/2)
 ka=G[1]+G[2]/7+sigma*F[6]-F[7]/7
 inputs=[cp(5),six,U,S,seven,H,E]
 fixed=[[Z,O,O/6,O/7,F[5]],[Z,O,O/7,Z,F[6]],[Z,Z,Z,O,Z],[Z,Z,O,Z,Z],
        [Z,O,Z,Z,F[7]],[Z,Z,Z,Z,ka],[Z,Z,Z,Z,G[3]]]
 for f,df in zip(inputs,fixed,strict=True):
  for z,t in zip(detc(f),df,strict=True):small(z-t)
 jj=lambda x:d['j'](V(x*lam)).x
 basis=lambda x:[d['j5'](V(x*lam)).x,jj(x),x*jj(x)]
 measured=[0,7,9,10,11]
 kap=aa[9]/nz(jj(c[9]));eta=AU[9]/nz(jj(c[9]))
 for i in measured:
  for f,v in zip(inputs,[c[i]**5,c[i]**6,Z,Z,c[i]**7,kap*jj(c[i]),eta*jj(c[i])],strict=True):small(f[i]-v)
 gen=[apply(S),mix(apply(seven),cp(8),-O/8),apply(H),apply(E)]
 for f,v in zip(gen,[O,-O/8,Z,Z],strict=True):small(f[7]-v)
 IW=M([basis(c[i])for i in [7,9,10]]);nz(IW.det())
 weights=colsolve(IW.transpose(),basis(c[11]))
 def mismatch(f):return f[11]-dot(weights,[f[i]for i in [7,9,10]])
 mis=[mismatch(f)for f in gen]
 # First eight high columns are independent exactly when the two last residuals
 # see the independent old contrast and new Jacobi columns (given nonzero j).
 delta=ka*eta-G[3]*kap;nz(delta)
 # One quartic controls the remaining two projected ninth discrepancies.
 q0=AP([0,-1,6,-10,5]);pf=q0*(O/nz(dot(nu,[q0(x)for x in c[:9]])))
 hp=[Z]*12;tj=[Z]*12
 for j,i in enumerate((9,10,11)):
  hp[i]=pf.integral()(c[i])-dot(T[j],[pf(x) for x in ys[:j+1]])
  tj[i]=dot(T[j],[jj(x)for x in ys[:j+1]])
  small(gen[2][i]-ka*hp[i]-kap*tj[i]);small(gen[3][i]-G[3]*hp[i]-eta*tj[i])
 hm=mismatch(hp);nz(hm)

 small(mis[0]);small(mis[1]);nz(mis[2]);nz(mis[3])
 if tag==1:ref_f=fixed;ref_m=mis;ref_k=[eta,kap];M7=m[7];RM=[m[7],m[8]]
 else:
  assert abs(m[7]-M7)>bb('6e-7')
  for row,other in zip(fixed,ref_f,strict=True):
   for x,y in zip(row,other,strict=True):small(x-y)
  for x,y in zip(mis,ref_m,strict=True):small(x-y)
  for x,y in zip([eta,kap],ref_k,strict=True):small(x-y)
 phi=d['phi_tree'](A);counts=[0,0,0,0]
 for n in range(1,10):
  for t in tree['trees'](n):
   f=mix(phi(t),cp(n-1),-bb(Q(n,tree['den'](t))))
   if n<=7:
    counts[0]+=1
    for i in measured:small(f[i])
   elif n==8:
    counts[1]+=1
    for i in measured:small(f[i]-f[9]*jj(c[i])/jj(c[9]))
   else:
    counts[2]+=1
    if 0 not in mismatch(f):counts[3]+=1
 assert counts==[85,115,286,48],counts
 print(f'Seed {tag}: same three suffix rows on the new coordinates; seven canonical detector columns and both physical adjoint laws replayed.')
 print('All 85+115 lower profiles matched; all 286 size-nine profiles checked. Two canonical high residuals vanish, two do not; 48 original failures certified.')
print('The two seeds have distinct seventh scalar moments; the normalized seven-column data, two order-eight amplitudes and four order-nine residuals match.')
