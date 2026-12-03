from contextlib import redirect_stdout
from io import StringIO
from os import environ
from pathlib import Path
from runpy import run_path
from hashlib import sha256
from math import prod
from flint import arb,arb_mat as M,arb_poly as P
from itertools import combinations
from functools import lru_cache
R=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parents[1]))
qsrc=R/'dirk14-degree-nine-endpoint-seed-transfer'
assert sha256((qsrc/'SHA256SUMS').read_bytes()).hexdigest()=='bb609d0a5a7318fea551d6727bea236834f042c1302f8078803516c36b708ec7'
for line in (qsrc/'SHA256SUMS').read_text().splitlines():
 h,f=line.split(maxsplit=1);assert sha256((qsrc/f).read_bytes()).hexdigest()==h
p=R/'dirk14-degree-nine-four-measured-ninth-conditions'
assert sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='ae9a1592925b32dd9490160dea12aadec577d32ccc0b69dc41d3c2ed8d7796b3'
for line in (p/'SHA256SUMS').read_text().splitlines():
 h,f=line.split(maxsplit=1);assert sha256((p/f).read_bytes()).hexdigest()==h
buf=StringIO()
with redirect_stdout(buf):d=run_path(str(p/'replay.py'))
assert buf.getvalue()==(p/'expected.txt').read_text()
prev,bb,Z,O,Q,dot,nz,tr,tree,V,form=[d[k]for k in ('prev','bb','Z','O','Q','dot','nz','tr','tree','V','form')]
s=prev['lam'];Y=P([0,1]);jp=Y*P([1,-27,225,-825,1485,-1287,429]);hp=Y*P([1,-20,120,-300,330,-132])
def small(t):
 assert 0 in t and abs(t).upper()<bb('1e-17'),t
def sol(K,f):return [v[0]for v in K.solve(M([[x]for x in f])).tolist()]
def vm(a,b):return [x*y for x,y in zip(a,b,strict=True)]
def adiff(f,g,k):return [x+k*y for x,y in zip(f,g,strict=True)]
def geval(p,x):return sum((z*x**k for k,z in enumerate(p)),V(0))
def geometry(c):
 z=[V(t,[O if i==m else Z for m in range(3)])for i,t in enumerate(c)]
 vr=V(s);a,b,k=-(z[0]+z[1]+z[2]),z[0]*z[1]+z[0]*z[2]+z[1]*z[2],-z[0]*z[1]*z[2]
 l=[V(1)/(geval(jp.coeffs(),u)*prod((u-v for j,v in enumerate(z)if j!=i),start=V(1)))for i,u in enumerate(z)]
 hh=[geval(hp.coeffs(),u)/geval(hp.coeffs(),vr)for u in z]
 f=[V(0),-vr*k,k-vr*b,b-vr*a,a-vr,V(1)];res=[]
 for n in range(3):
  q=[V(0)]*(n+1)+[t/(j+n+1)for j,t in enumerate(f)]
  g=geval(q,vr);res.append(sum((ll*(geval(q,u)-h*g)for ll,u,h in zip(l,z,hh)),V(0)))
 return M([[r.x]for r in res]),M([r.g for r in res])
pos=[bb(x)for x in ('.06352567002210606','.20238685866989628','.392719141115601')]
for _ in range(5):
 f,J=geometry(pos);dd=J.solve(f);pos=[(x-dd[i,0]).mid()for i,x in enumerate(pos)]
radius=bb('1e-66');box=[x+arb(0,radius.upper())for x in pos]
f,J=geometry(pos);_,JB=geometry(box);Y0=J.inv();R0=Y0*f;II=M([[O if i==j else Z for j in range(3)]for i in range(3)])
res=II-Y0*JB;L=max(sum((abs(res[i,j]).upper()for j in range(3)),Z)for i in range(3));d0=max(abs(x[0]).upper()for x in R0.tolist())
assert L<bb('1e-26') and d0<radius/10 and d0+L*radius<radius
# X is the donor coordinate, y the physical abscissa. Geometry was solved in y.
ys=[x/s for x in box];jc=[jp(x)for x in box];hc=[hp(x)/nz(hp(s))for x in box]
ell=[O/nz(jc[i]*prod((y-z for j,z in enumerate(ys)if i!=j),start=O))for i,y in enumerate(ys)]
Q0=Y*(Y-1)*P([1,-5,5]);Q1=Y*(Y-1)*P([-1,9,-21,14]);qs=[Q0,Q1]
def functional(r):
 es=[q(r)for q in qs];js=[q.integral()(r)for q in qs]
 def hilb(q):
  return sum((q[n]*sum((r**j/(n-j) for j in range(n)),Z)for n in range(1,q.degree()+1)),Z)
 hb=[hilb(q)for q in qs];hh=[hilb(q.integral())for q in qs];det=lambda a,b:a[0]*b[1]-a[1]*b[0]
 aa,be,ce=det(js,es),-(det(js,hb)+det(hh,es)),det(hh,hb)
 dis=be**2-4*aa*ce;assert dis>0
 alpha=(-be-dis.sqrt())/(2*nz(aa))
 F=lambda q:alpha*q(r)-hilb(q)
 sg=F(Q0.integral())/nz(F(Q0));fk=[F(Y**k)for k in range(8)]
 K=M([[O if j==0 else Z for j in range(5)],[O]*5,[O/(j+1)for j in range(5)],[O/(j+2)for j in range(5)],fk[:5]])
 p5=P(sol(K,[Z,O,O/6,O/7,fk[5]]));ps=P(sol(K,[Z,O,O/7,Z,fk[6]]));pu=P(sol(K,[Z,Z,Z,O,Z]))
 W=Y**5-p5;D=Y**6-ps
 u,v,w=ys
 t0=W.integral()(u)/nz(W(u));ek=(D.integral()(u)-t0*D(u))/nz(jc[0]);ep=(pu.integral()(u)-t0*pu(u))/jc[0]
 K2=M([[W(u),W(v)],[D(u),D(v)]]);nz(K2.det())
 t21,t22=sol(K2,[W.integral()(v),D.integral()(v)-ek*jc[1]])
 gate=pu.integral()(v)-t21*pu(u)-t22*pu(v)-ep*jc[1]
 return locals()
lo,hi=Q('-.390185'),Q('-.390183');slo=functional(bb(lo))['gate'];shi=functional(bb(hi))['gate'];assert slo*shi<0
# The unique cubic root is fixed first. Bisect the separate pole with uniform
# signs over its certified clock box, without assuming uniqueness of the pole.
sgn=1 if slo>0 else -1
for _ in range(225):
 mid=(lo+hi)/2;g=functional(bb(mid))['gate']
 if 0 in g:break
 if sgn*g>0:lo=mid
 else:hi=mid
r=bb((lo+hi)/2)+arb(0,bb((hi-lo)/2).upper());assert hi-lo<Q(1,10**47)
assert functional(bb(lo))['gate']*functional(bb(hi))['gate']<0
D=functional(r);alpha,sigma,F=[D[k]for k in ('alpha','sg','F')];small(D['gate'])
# The row combination which interpolates the Jacobi shape is fixed by three
# independent scalar polynomials; all three nodal-cubic multiples have vanished.
F3=[Y*(Y-1)*Y**k for k in range(3)]
MU=sol(M([[q(x)for x in ys]for q in F3]),[dot(ell,[q.integral()(x)-b*q.integral()(O)for x,b in zip(ys,hc)])for q in F3])
T=[[D['t0']],[D['t21'],D['t22']]]
T.append([(MU[j]-sum((ell[i]*T[i][j]for i in range(2)if j<=i),Z))/ell[2]for j in range(3)])
for k in range(6):
 q=Y*(Y-1)*Y**k;H=[q.integral()(x)-dot(row,[q(u)for u in ys])for x,row in zip(ys,T)]
 small(dot(ell,[z-b*q.integral()(O)for z,b in zip(H,hc)]))
# Construct a genuine endpoint-Christoffel seed with the required pole. Pick
# z=1/3; its w(0)=1/16 identity and pole formula are exact rational identities
# from the cited held-pole construction, independent of the central direction.
z=O/3;aa=944-5435*z+4640*z*z-r*7*(235-1360*z+1180*z*z)
b=-1088+6284*z-5435*z*z-r*7*(-268+1555*z-1360*z*z);e=188-1088*z+944*z*z-r*7*(46-268*z+235*z*z)
roots=[(-b+t*(b*b-4*aa*e).sqrt())/(2*nz(aa))for t in (-1,1)];t=min(roots);assert bb('.21')<t<bb('.22')
v=(32*t*z-9*t-9*z+4)/nz(140*t*z-32*t-32*z+9);xx=[Z,t,4*O/7,v,z,5*O/7,O]
mm=lambda x:M([[a**k for a in x]for k in range(len(x))])
beta=sol(mm(xx),[O/(k+1)for k in range(7)]); small(beta[0]-O/16)
assert min(abs(x).lower()for x in beta)>bb('.01')
wx=[O/nz(w*prod((x-y for j,y in enumerate(xx)if i!=j),start=O))for i,(x,w)in enumerate(zip(xx,beta))]
P0=P([16,-120,240,-140]);hh=[Z]+[P0(x) for x in xx[1:]];hh=[q*xx[1]**3/(6*nz(hh[1]))for q in hh];yy=[O-x for x in xx]
ks=[x*y*z for x,y,z in zip(xx,yy,wx)];ks=[k*yy[5]**3/(6*nz(ks[5]))for k in ks]
B=[[Z]*7 for _ in range(7)];tgt=lambda x,h,i,j:beta[i]*(x[i]**(j+1)/(j+1)+(h[i]if j==2 else Z))
for i in range(4):
 n=min(i+1,3);B[i][:n]=sol(mm(xx[:n]),[tgt(xx,hh,i,j)for j in range(n)])
for j in range(7):
 ii=list(range(max(4,j),7));tap=sol(mm([yy[i]for i in ii]),[tgt(yy,ks,j,l)-sum((B[i][j]*yy[i]**l for i in range(4)),Z)for l in range(len(ii))])
 for i,vv in zip(ii,tap):B[i][j]=vv
A8=[[a/beta[i]for a in row]+[Z]for i,row in enumerate(B)]+[beta+[Z]]
C8=xx+[O];br=[b/nz(x-r)for b,x in zip(beta,xx)]+[Z];vs=O/nz(alpha+sum(br,Z));eta=[vs*b for b in br]
G=sol(M([[O if j==0 else Z,O,O/(j+1),O/(j+2)]for j in range(4)]),[F(Y**(k+1))/(k+1)-sigma*F(Y**k)for k in range(4)])
for k in range(6):small(dot(G,[O if k==0 else Z,O,O/(k+1),O/(k+2)])+sigma*F(Y**k)-F(Y**(k+1))/(k+1))
at=[vs*((G[0]if i==0 else Z)+(G[1]if i==7 else Z)+(beta+[Z])[i]*(G[2]+G[3]*x))+dot(eta,[row[i]for row in A8])-sigma*eta[i]for i,x in enumerate(C8)]
A9=[row[:i+1]for i,row in enumerate(A8)]+[at+[sigma]];c9=C8+[r]
for i,row in enumerate(A9):small(sum(row,Z)-c9[i])
phi=d['phi_tree'](A9);F6=[];F7=[]
for n in range(1,8):
 for t0 in tree['trees'](n):
  f=adiff(phi(t0),[x**(n-1)for x in c9],-bb(Q(n,tree['den'](t0))))
  small(f[0]);small(f[7]);small(f[8]-dot(eta,f[:8]));F7.append(f)
  if n<=6:F6.append(f)
_,ii,_,_=form(F6,k=4);F6=[F6[k]for k in ii[:4]];piv=M([[x**k for x in c9]for k in range(5)]+F6);nz(piv.det())
A=A9[:];c=c9+ys
for i,row in enumerate(T):
 y=ys[i];ear=sol(piv,[y**(k+1)/(k+1)-dot(row,[x**k for x in ys[:i+1]])for k in range(5)]+[Z]*4);A.append(ear+row)
for i,row in enumerate(A):small(sum(row,Z)-c[i])
phi=d['phi_tree'](A);sel=[0,7,9,10,11];counts=[0,0,0];trank=[]
for n in range(1,10):
 for t0 in tree['trees'](n):
  f=adiff(phi(t0),[x**(n-1)for x in c],-bb(Q(n,tree['den'](t0))))
  if n<=7:
   counts[0]+=1
   for i in sel:small(f[i])
  elif n==8:
   counts[1]+=1
   for i in sel:small(f[i]-f[9]*jp(s*c[i])/jc[0])
  else:
   counts[2]+=1;small(f[0]);small(dot(ell,[f[9+j]-hc[j]*f[7]for j in range(3)]))
assert counts==[85,115,286]
# Expose the high-grade physical span rather than relying on a numerical rank.
cp=lambda n:[a**n for a in c];apply=lambda f:[dot(row,f)for row in A]
h=adiff(apply(cp(2)),cp(3),-O/3);d7=vm(cp(3),h);rho6=adiff(apply(cp(6)),cp(7),-O/7)
F8=[f+[Z]*3 for f in F6]+[d7,vm(c,d7),rho6,apply(d7)]
rr,ix,_,_=form(tr(F8),k=8);assert rr==8
minor=M([tr(F8)[i]for i in ix[:8]]).det();assert abs(minor)>bb('2e-21')
assert max(abs(x).upper()for row in A for x in row)<bb('7.60')
assert bb('.06352566')<box[0]<bb('.06352568') and bb('.20238685')<box[1]<bb('.20238687') and bb('.39271913')<box[2]<bb('.39271915')
assert bb('-1.271')<alpha<bb('-1.270') and bb('.4076')<sigma<bb('.4077')
print('Intrinsic cubic: outward three-variable contraction. New physical clocks in (.06352,.06353), (.20238,.20239), (.39271,.39273).')
print('Compatible real Cauchy pole in (-.390185,-.390183); actual 7-stage donor, clean eighth row, and rank-preserving ninth row reconstructed.')
print('All 85 original profiles pure on five measured rows; all 115 size-eight profiles have the Jacobi trace. All 286 size-nine profiles lie in the required three-dimensional space.')
print('Eight actual defect columns independent; this is a 12-row inlet, not a complete order-14 method.')
