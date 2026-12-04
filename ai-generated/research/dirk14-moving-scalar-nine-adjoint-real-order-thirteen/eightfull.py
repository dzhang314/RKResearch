from pathlib import Path
import sys,hashlib
previous=Path(__file__).resolve().parents[1]/'dirk14-eight-row-five-rough-moving-real-inlet'
assert hashlib.sha256((previous/'SHA256SUMS').read_bytes()).hexdigest()=='b8e7522fed89f63d49f5da808564997fe155c2494c01997ce675bb89be54d2aa'
for line in (previous/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split();assert hashlib.sha256((previous/name).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(previous))
from eightbuild import build,sole,nz,fit,dp,check
from eightsuffix import *
from functools import lru_cache
def zero(v,tol='1e-48'):
 for z in v:assert 0 in z and abs(z)<A(tol),z
def av(aa,v):return [dp(r,v)for r in aa]
def cp(c,k):return [t**k for t in c]
def hp(t):
 p=P([O]);X=P([Z,O])
 for a in t:p*=X-a
 return p
def reverse6():
 E=build();u=E['u'];x,e,z,s,n0,m0,ww=u;s,n,m=s,n0,m0;sv=make(u,0);hh,cert=certtail(sv,[".48183744785336",".5722868734280","-.855164417578155",".237126028967844"]);th,d,w,u6=hh;pb,v,mu,M5,M6=sv(list(map(D,hh)),True);mu=[z.v for z in mu];pb=P([z.v for z in pb]);v=v.v;M5=[z.v for z in M5];M6=[z.v for z in M6];X=P([Z,O]);Q0=E['f1']*s**4/nz(E['pk'].v);eta=s*E['eta'];Qm=(X-eta)*(O/Q0);Qb=Qm(1-d*X);pm=E['pp'];vi=E['vs'];ss=E['ss'];weights=E['ww'];om=lambda z:weights[next(i for i,t in enumerate(ss)if t is z)];gfun=lambda c:pm(c)/nz(Qm(c))
 H=[[M6[j],M5[j],M5[j+1],M6[j+1]/(j+1)]for j in range(1,6)];b=[M5[j+1]/(j+1)for j in range(1,6)];ix=max(combinations(range(5),4),key=lambda t:float(abs(M([H[i]for i in t]).det())));coef=sole(M([H[i]for i in ix]),[b[i]for i in ix]);r=u6+coef[-1];zero([dp(ri,coef)-Bi for ri,Bi in zip(H,b)]);S=X-(1-d*r);RB=S(1-d*X)
 def bdet(j):
  h=[Z,j]
  for i in range(1,6):h.append(u6*h[-1]+M5[i])
  return M([[h[k],M5[k],M5[k+1],h[k+1]/(k+1),M5[k+1]/(k+1)]for k in range(1,6)]).det()
 nz((bdet(O)+bdet(-O)-2*bdet(Z))/2);K=P([sum((pb[k]*mu[k-j]for k in range(j+1,5)),Z)for j in range(4)]);vv=[(1-z)/d for z in vi];H3=fit(vv,[-t*Qb(t)/nz((t-1)*K(t))for t in vv]);hs=[isolated(H3,(1-float(t))/float(d))for t in('.83150801','.67966944','.54334843')]+[O,w,u6];tail=[1-d*t for t in hs];old=[s*t for t in E['ts']];B5=hp(old);H6=hp(tail)
 C3=fit(vi,[-Qm(a)**2*S(a)/nz(om(a)*pm.derivative()(a)*B5(a)*H6(a))for a in vi]);kap=1/nz(C3[3]);fresh=[isolated(C3,z)for z in('.46351344','.70041054','.89931582')];G=hp(old+fresh+tail)
 Rg=lambda z:(z,kap*Qm(z)**2*S(z)/nz(pm(z)*G.derivative()(z)),Q0*pm(z),gfun(z))
 def measured(z):return z,om(z),Z,Z
 h1=E['h0']*s**3;hide=E['f'][1]*s**4;cxh=s*E['c'][1];rows=[measured(ss[0]),(cxh,Z,hide,hide/nz(cxh-eta))]+[Rg(t)for t in old]+[measured(ss[1])]+[Rg(t)for t in fresh]+[measured(ss[2]),measured(ss[3])]+[Rg(t)for t in reversed(tail)]+[measured(ss[4])]
 c,bw,f,g=map(list,zip(*rows));h=[Z,h1]+[Z]*18
 for j,t in enumerate(c):
  for q in c[:j]:nz(t-q)
 return locals()
def tableau():
 Q=reverse6();c,bw,f,g,h,E,s=map(Q.get,('c','bw','f','g','h','E','s'));d=Q['d'];hs=Q['hs'];v=Q['v'];PB=Q['pb'];QB=Q['Qb'];RB=Q['RB'];X=Q['X'];cx=[z/s for z in c];hz=[z/s**3 for z in h];fz=[z/s**4 for z in f];gz=[z/s**3 for z in g];fs=[cp(cx,j)for j in range(6)]+[hz,fz,[t*z for t,z in zip(cx,fz)]];a=[[x for x in row[:8]]+[Z]*12 for row in E['R'][:8]];B0,L0,U,V,ka=map(E.get,('B','L','U','V','ka'))
 tar=[cx,[t*t/2 for t in cx],[t**3/3+y for t,y in zip(cx,hz)],[t**4/4+ka*z for t,z in zip(cx,fz)],[t**5/5+B0(t)*z for t,z in zip(cx,fz)],[t**6/6+U(t)*z for t,z in zip(cx,gz)],fz,[L0(t)*z for t,z in zip(cx,fz)],[V(t)*z for t,z in zip(cx,gz)]]
 for j in range(9):
  delta=(dp(a[1],fs[j])-tar[j][1])/nz(hz[1]);tar[j]=[y+delta*z for y,z in zip(tar[j],hz)];zero([dp(ri,fs[j])-zz for ri,zz in zip(a,tar[j])])
 mm=M([k[:9]for k in fs]);nz(mm.det())
 for i in range(8,20):a.append(sole(mm,[rr[i]for rr in tar])+[Z]*11)
 for v0,tg in zip(fs,tar):zero([v-y for v,y in zip(av(a,v0),tg)])
 a=[[s*t for t in row]for row in a];yy=[(1-z)/d for z in c]
 # Construct every physical adjoint row from the nine complete scalar and marked moments.
 xx=[Z]+hs+[v];gg=[Z]+[PB(z)/nz(QB(z))for z in hs]+[Z];kp=[X**j for j in range(4)]+[P([]),X**4,P([]),X**5,P([])];lp=[P([])]*4+[P([O]),P([]),X,P([]),X**2]
 M0=[[p(t)+z*l(t)for t,z in zip(xx,gg)]for p,l in zip(kp,lp)];dr=[P([]),P([]),RB*(hs[0]**3/nz(6*gg[1]))]
 def tt(j,i):return kp[j].integral()(xx[i])+gg[i]*dr[j](xx[i])/nz(RB(xx[i]))
 def tap(i):return sole(M([t[:i]for t in M0[:i]]),[tt(j,i-1)for j in range(i)])
 rr=[tap(i)for i in(1,2,3)]
 def interp(j):
  l=len(rr)-1;return fit(hs[:l],[(dp(r,M0[j])-kp[j].integral()(xx[i]))/nz(gg[i])for i,r in enumerate(rr)if i])
 for j in(3,4):dr.append(interp(j)*RB)
 rr.append(tap(4))
 for j in(5,6):dr.append(interp(j)*RB)
 rr.extend([tap(5),tap(6)])
 for j in(7,8):dr.append(fit(hs[:5],[RB(xx[i])*(dp(r,M0[j])-kp[j].integral()(xx[i]))/nz(gg[i])for i,r in enumerate(rr)if i]))
 rr.extend([tap(7),tap(8)])
 for i,r in enumerate(rr):zero([dp(r,M0[j])-tt(j,i)for j in range(9)])
 lrow=[[b*(p(t)+z*q(t))for b,t,z in zip(bw,yy,g)]for p,q in zip(kp,lp)];rhs=[[d*b*(p.integral()(t)+z*q(t)/nz(RB(t)))for b,t,z in zip(bw,yy,g)]for p,q in zip(kp,dr)]
 def lt(q,a):return [sum((q[i]*a[i][j]for i in range(20)),Z)for j in range(20)]
 res=[[q-u for q,u in zip(y,lt(l,a))]for y,l in zip(rhs,lrow)]
 for rr0 in res:zero([dp(rr0,v0)for v0 in fs])
 HM=M([v0[11:]for v0 in lrow]);sol=HM.solve(M(res)).tolist();zero([z for i,row in enumerate(sol,11)for j,z in enumerate(row)if j>i])
 for i,r0 in enumerate(sol,11):
  for j,z in enumerate(r0):
   if j<=i:a[i][j]+=z
 for v0,tg in zip(fs,tar):zero([z-s*y for z,y in zip(av(a,v0),tg)])
 for r0,dd in zip(lrow,rhs):zero([z-q for z,q in zip(lt(r0,a),dd)])
 print('reverse-six moment solution',*[z.str(11)for z in Q['hh']],Q['r'].str(12));print('four variable contraction',*[z.str(8)for z in Q['cert']]);print('physical eta/zeta',Q['eta'].str(12),(1-Q['d']*Q['r']).str(12));print('actual 20-stage correction minors',mm.det().str(7),HM.det().str(7));return c,bw,f,g,h,a,Q
if __name__=='__main__':tableau()
