from new_geometry import *
def cp(c,j):return [t**j for t in c]
def av(A,v):return [dot(row,v)for row in A]
def lt(q,A):return [sum((q[i]*A[i][j]for i in range(20)),Z)for j in range(20)]
def zero(v,tol='1e-49'):
 for z in v:assert 0 in z and abs(z)<A(tol),z
def mx(v):return max((abs(z).upper()for z in v),default=Z)
def tableau():
 pm=(3,8,0,1,4,7,5,6,2);mpos=15
 # mpos is a zero-indexed position in [9..18]. The final clock is fixed at one.
 m=mset[-1];prefix=[meas(Z),(u*s,Z,oldmark[1]*s**4),rough(known[0],knownz[0]),rough(known[1],knownz[1]),rough(known[2],knownz[2]),meas(s)]+[rough(t,z)for t,z in zip(known[3:6],knownz[3:6])]
 fresh=[rough(rr[j])for j in pm];fresh.insert(mpos-9,meas(m));rows=prefix+fresh+[rough(O,knownz[-1])]
 c,w,f=map(list,zip(*rows));h=[Z,s**3*h2]+[Z]*18;cx=[t/s for t in c];fz=[t/s**4 for t in f];hz=[v/s**3 for v in h]
 l=Z;ref=[[Z],[u/2,u/2],[u/6,(5-7*u)/6,O/6],[(36*l*u+5*u-5)/(6*(12*l-5)),(72*l*u-36*l-15*u+10)/(6*(12*l-5)),-5*(7*u-2)/(6*(12*l-5)),-(u-1)/2],[O/6,-(36*l*u-36*l-20*u+15)/6,-5*(u-1)/6,(12*l-5)*(u-1)/2,Z],[O/12,l,5*O/12,5*O/12-l,O/12,Z]]
 aa=[q+[Z]*(20-len(q))for q in ref];fs=[cp(cx,j)for j in range(4)]+[hz,fz];af=av(aa,fz);fb=fit0([cx[j]for j in(2,4)],[af[j]/fz[j]for j in(2,4)]);hf=(af[1]-fz[1]*fb(cx[1]))/hz[1];c3=av(aa,cp(cx,3));dh=(c3[1]-cx[1]**4/4-3*fz[1])/hz[1]
 tar=[cx,[t*t/2 for t in cx],[t**3/3+h for t,h in zip(cx,hz)],[t**4/4+3*z+dh*h for t,z,h in zip(cx,fz,hz)],fz,[z*fb(t)+hf*h for t,z,h in zip(cx,fz,hz)]]
 for j in range(6):zero([dot(row,fs[j])-tar[j][i]for i,row in enumerate(aa)])
 EQ=[];TW=[]
 for p,q,b,jp in zip(Ps,Qs,BB,JP):
  ae=-(p(u)+fz[1]*q(u))/hz[1];at=-(jp(u)+fz[1]*b(u))/hz[1];E=[p(t)+z*q(t)+ae*h for t,z,h in zip(cx,fz,hz)];W=[jp(t)+z*b(t)+at*h for t,z,h in zip(cx,fz,hz)];zero(E[:6]+W[:6]);EQ.append(E);TW.append(W)
 fs+=EQ;tar+=TW
 for i in range(6,20):
  n=min(i+1,9);sub=M([q[:n]for q in fs[:n]]);row=sole(sub,[q[i]for q in tar[:n]])+[Z]*(20-n);aa.append(row)
 for v,q in zip(fs,tar):zero([a-b for a,b in zip(av(aa,v),q)])
 aa=[[s*z for z in row]for row in aa]

 Wp=[];Ep=[]
 rout=[known[j]for j in(0,1,3,4,5)];zout=[knownz[j]for j in(0,1,3,4,5)]
 mt=M([[ww*t**k for t,ww in zip(c[10:],w[10:])]for k in range(6)]+[[ww*zz*t**k for t,ww,zz in zip(c[10:],w[10:],f[10:])]for k in range(4)])
 for j in range(3):
  p=X*(X-s)*fit0(rout,[-zz*t**j/t for t,zz in zip(rout,zout)]);q=(X-s)*X**j;ip=p.integral()
  eh=-(p(c[1])+f[1]*q(c[1]))/nz(h[1]);ev=[p(t)+zz*q(t)+eh*v for t,zz,v in zip(c,f,h)];zero(ev[:9],'1e-35')
  tar0=[(ip*X**k).integral()(O)for k in range(6)]+[Z]*4;tw=[Z]*10+sole(mt,tar0)
  Ep.append(ev);Wp.append(tw)
 for i in range(9,20):
  n=min(i+1,12);bb=fs+Ep[:n-9];out=[[s*y for y in v]for v in tar]+Wp[:n-9]
  co=sole(M([v[:n]for v in bb]),[v[i]for v in out])+[Z]*(20-n)
  aa[i]=co
 for e,wdes in zip(Ep,Wp):zero([a-b for a,b in zip(av(aa,e),wdes)],'1e-32')

 y=[1-t for t in c];by=[[z*t**j for t,z in zip(y,w)]for j in range(7)];ell=[[z*d*t**j for t,z,d in zip(y,w,f)]for j in range(5)]
 def dif(v,w):return [z-t for z,t in zip(v,w)]
 def ds(j,bb):return [z-t/(j+1)for z,t in zip(lt(by[j],bb),by[j+1])]
 def add(bb,loc,vv,rr):
  C=M([v[loc:loc+len(vv)]for v in vv]);co=C.solve(M(rr)).tolist();ob=[]
  for k,ro in enumerate(co):
   for j,z in enumerate(ro):
    if loc+k>=j:bb[loc+k][j]+=z
    else:ob.append(z)
  zero(ob);return C.det()
 d12=add(aa,18,by[:2],[[-v for v in ds(j,aa)]for j in(0,1)]);d2=ds(2,aa);ga=d2[18]/nz(ell[1][18]);cd2=[ga*z for z in ell[1]]
 d23=add(aa,17,by[:3],[[Z]*20]*2+[dif(cd2,d2)])
 def fitr(q):
  co=sole(M([[ell[j][i]for j in(1,2)]for i in(17,18)]),[q[i]for i in(17,18)])
  return [sum((co[j-1]*ell[j][i]for j in(1,2)),Z)for i in range(20)]
 rd3=ds(3,aa);re=lt(ell[1],aa);dd3=fitr(rd3);ee3=fitr(re);crows=by[:4]+[ell[1]]
 d45=add(aa,15,crows,[[Z]*20]*3+[dif(dd3,rd3),dif(ee3,re)])
 B6=[cp(c,j)for j in range(6)]+[h,f,[z*t for t,z in zip(c,f)]]
 B7=[cp(c,j)for j in range(7)]+[h]+[[z*t**j for t,z in zip(c,f)]for j in range(4)]
 dloc=M([z[:12]for z in B7]);nz(dloc.det())
 B8=[cp(c,j)for j in range(8)]+[h]+[[z*t**j for t,z in zip(c,f)]for j in range(5)]+Wp[:2]
 for v,q in zip(fs,tar):zero([a-s*b for a,b in zip(av(aa,v),q)],'1e-28')
 for v,q in zip(Ep,Wp):zero([a-b for a,b in zip(av(aa,v),q)],'1e-28')
 for v in [ds(0,aa),ds(1,aa),dif(ds(2,aa),cd2),dif(ds(3,aa),dd3),dif(lt(ell[1],aa),ee3)]:zero(v,'1e-28')
 for v in [ds(4,aa),ds(5,aa),lt(ell[0],aa),lt(ell[2],aa),lt(ell[3],aa)]:zero([dot(v,z)for z in B7],'1e-27')
 out=[ds(4,aa),lt(ell[0],aa),lt(ell[2],aa)];cn=M([v[:16]for v in B8]);det16=cn.det();nz(det16)
 target16=[sole(cn,[-dot(r,v)for v in B8])for r in out];M8=M([v[12:]for v in crows+[by[4],ell[0],ell[2]]]);sol=M8.solve(M([[Z]*16]*5+target16)).tolist()
 illegal=[z for i,row in enumerate(sol)for j,z in enumerate(row)if 12+i<j]
 for j in range(14):zero([dot(w,cp(c,j))-O/(j+1)])
 for nk,degree in ((1,10),(2,7),(3,2)):
  for j in range(degree+1):zero([dot(w,[z**nk*t**j for t,z in zip(c,f)])])
 for v in [cp(c,j)for j in range(8)]+[h]+[[z*t**j for t,z in zip(c,f)]for j in range(5)]+Wp:
  for el in ell[:4]:zero([dot(el,v)])
 return c,w,f,h,aa,B6,B7,B8,Wp,(d12,d23,d45,dloc.det(),det16,M8.det()),illegal
