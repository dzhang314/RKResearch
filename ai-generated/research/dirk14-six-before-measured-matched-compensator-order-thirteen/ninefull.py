from ninejoint import *
from ninebuild import eval9
from eightfull import *
import ninejoint as nj
from ninecert import mondiv
def reverse9():
 u,cert,tg=nj.proof();qq=nj.model(D(nj.a0),list(map(D,u)),True)
 get=lambda k:qq[k].v;val=lambda k:[z.v for z in qq[k]];pol=lambda k:P(val(k))
 s=get('l');sM=get('s');n,m=get('n'),get('m');ts=val('ts');old=val('old');f6=get('t6');vi=val('vs');eta0=get('eta');pm=pol('pm');X=P([Z,O]);E=eval9(dict(t=ts,eta=eta0,T=pol('T'),l=s,s=sM,n=n,m=m,virtual=vi),f6)
 f1=E['f1'];Q0=f1*s**4/nz(pm(s));eta=s*eta0;Qm=(X-eta)*(O/Q0);gfun=lambda z:pm(z)/nz(Qm(z));d=get('d');w=get('q');u6=get('e');th=get('th');hh=[th,d,w,u6];r=get('r');rb=1-d*r;S=X-rb;RB=S(1-d*X);Qb=Qm(1-d*X);pb=pm(1-d*X);v=get('v');M5=val('M5');M6=val('N');mu=val('mu');weights=val('weights');om=val('om');K0=pol('kr');vv=val('zb')
 H3=fit(vv,[-t*Qb(t)/nz((t-1)*K0(t))for t in vv]);hr=[isolated(H3,t)for t in('.34585822','.82762166','11.87514592')];hs=hr+[O,w,u6];tail=[1-d*t for t in hs];B5=hp(old[:-1]);H6=hp(tail);C3=fit(vi,[-Qm(a)**2*S(a)/nz(omv*pm.derivative()(a)*B5(a)*H6(a))for a,omv in zip(vi,om)]);kap=1/nz(C3[3]);pfresh,rem=mondiv(C3,P([-old[-1],O]));zero(rem.coeffs());fresh=[isolated(pfresh,z)for z in('.24369015','.79427695')];G=hp(old+fresh+tail)
 Rg=lambda z:(z,kap*Qm(z)**2*S(z)/nz(pm(z)*G.derivative()(z)),Q0*pm(z),gfun(z))
 def measured(z,k):return z,weights[k],Z,Z
 h1=E['h0']*s**3;hide=E['f'][1]*s**4;cxh=s*E['c'][1];rows=[measured(Z,0),(cxh,Z,hide,hide/nz(cxh-eta))]+[Rg(t)for t in old]+[measured(sM,6)]+[Rg(t)for t in fresh]+[measured(n,8),measured(m,4)]+[Rg(t)for t in reversed(tail)]+[measured(O,1)]
 c,bw,f,g=map(list,zip(*rows));h=[Z,h1]+[Z]*18
 for j,t in enumerate(c):
  for b in c[:j]:nz(t-b)
 for y in vi:
  for z in c:nz(y-z)
 nz(eta-rb);nz(G.derivative()(old[-1]));nz(pfresh(old[-1]));assert len(c)==20
 H=[[M6[j],M5[j],M5[j+1],M6[j+1]/(j+1)]for j in range(1,6)];b=[M5[j+1]/(j+1)for j in range(1,6)];co=val('coeff');zero([dp(ri,co)-bi for ri,bi in zip(H,b)])
 def det6(x):
  a=[Z,x]
  for j in range(1,6):a.append(u6*a[-1]+M5[j])
  return M([[a[j],M5[j],M5[j+1],a[j+1]/(j+1),M5[j+1]/(j+1)]for j in range(1,6)]).det()
 nz(det6(O)+det6(-O)-2*det6(Z));print('matched cubic sixth root, two paid fresh rows',old[-1].str(13),*[t.str(13)for t in fresh]);print('genuine scalar family d(b,s,n,m)/da',*[tg[i].str(10)for i in (0,5,7,3)]);return locals()

def tableau():
 Q=reverse9();c,bw,f,g,h,E,s=map(Q.get,('c','bw','f','g','h','E','s'));d=Q['d'];hs=Q['hs'];v=Q['v'];PB=Q['pb'];QB=Q['Qb'];RB=Q['RB'];X=Q['X'];cx=[z/s for z in c];hz=[z/s**3 for z in h];fz=[z/s**4 for z in f];gz=[z/s**3 for z in g];fs=[cp(cx,j)for j in range(6)]+[hz,fz,[t*z for t,z in zip(cx,fz)]];a=[[x for x in row[:9]]+[Z]*11 for row in E['a'][:9]];B0,L0,U,V,ka=map(E.get,('B','L','U','V','ka'))
 tar=[cx,[t*t/2 for t in cx],[t**3/3+y for t,y in zip(cx,hz)],[t**4/4+ka*z for t,z in zip(cx,fz)],[t**5/5+B0(t)*z for t,z in zip(cx,fz)],[t**6/6+U(t)*z for t,z in zip(cx,gz)],fz,[L0(t)*z for t,z in zip(cx,fz)],[V(t)*z for t,z in zip(cx,gz)]]
 for j in range(9):
  delta=(dp(a[1],fs[j])-tar[j][1])/nz(hz[1]);tar[j]=[y+delta*z for y,z in zip(tar[j],hz)];zero([dp(ri,fs[j])-zz for ri,zz in zip(a,tar[j])])
 mm=M([k[:9]for k in fs]);nz(mm.det())
 for i in range(9,20):a.append(sole(mm,[rr[i]for rr in tar])+[Z]*11)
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
 print('reverse-six moment solution',*[z.str(11)for z in Q['hh']],Q['r'].str(12));print('joint 17-variable contraction',*[z.str(8)for z in Q['cert']]);print('physical eta/zeta',Q['eta'].str(12),(1-Q['d']*Q['r']).str(12));print('actual 20-stage correction minors',mm.det().str(7),HM.det().str(7));return c,bw,f,g,h,a,Q
if __name__=='__main__':tableau()
