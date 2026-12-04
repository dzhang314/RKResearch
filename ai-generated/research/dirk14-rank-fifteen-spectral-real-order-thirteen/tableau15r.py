from nodes15r import *
def cp(c,j):return [t**j for t in c]
def av(A,v):return [dot(row,v)for row in A]
def lt(q,A):return [sum((q[i]*A[i][j]for i in range(20)),Z)for j in range(20)]
def zero(v,tol='1e-21'):
 for z in v:assert 0 in z and abs(z)<A(tol),z
def mx(v):return max((abs(z).upper()for z in v),default=Z)
def tableau(mid=(4,2,3,0,1)):
 c,w,f,h,BB,E7p,W8p,pm=gen(mid);cx=[t/s for t in c];fz=[z/s**4 for z in f];hz=[p/s**3 for p in h]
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

 for i in range(9,20):
  n=min(i+1,12);bs=fs+E7p[:n-9];zs=[[s*t for t in v]for v in tar]+W8p[:n-9]
  aa[i]=sole(M([v[:n]for v in bs]),[v[i]for v in zs])+[Z]*(20-n)
 for ie,wi in zip(E7p,W8p):zero([a-b for a,b in zip(av(aa,ie),wi)],'1e-21')

 y=[1-t for t in c];by=[[z*t**j for t,z in zip(y,w)]for j in range(8)];ell=[[z*d*t**j for t,z,d in zip(y,w,f)]for j in range(5)]
 def dif(v,w):return [z-t for z,t in zip(v,w)]
 def ds(j,bb):return [z-t/(j+1)for z,t in zip(lt(by[j],bb),by[j+1])]
 def add(bb,loc,vv,rr):
  C=M([v[loc:loc+len(vv)]for v in vv]);co=C.solve(M(rr)).tolist();ob=[]
  for k,ro in enumerate(co):
   for j,z in enumerate(ro):
    if loc+k>=j:bb[loc+k][j]+=z
    else:ob.append(z)
  zero(ob);return C.det()
 d12=add(aa,18,by[:2],[[-v for v in ds(j,aa)]for j in(0,1)]);d2=ds(2,aa);ga=d2[18]/nz(ell[0][18]);cd2=[ga*z for z in ell[0]]
 d23=add(aa,17,by[:3],[[Z]*20]*2+[dif(cd2,d2)])
 def fitr(q):
  rp=[ell[0],ell[1]]
  co=sole(M([[v[i]for v in rp]for i in(17,18)]),[q[i]for i in(17,18)])
  return [sum((a*v[i]for a,v in zip(co,rp)),Z)for i in range(20)]
 rd3=ds(3,aa);re=lt(ell[0],aa);dd3=fitr(rd3);ee3=fitr(re);crows=by[:4]+[ell[0]]
 d45=add(aa,15,crows,[[Z]*20]*3+[dif(dd3,rd3),dif(ee3,re)])
 B6=[cp(c,j)for j in range(6)]+[h,f,[z*t for t,z in zip(c,f)]]
 B7=[cp(c,j)for j in range(7)]+[h]+[[z*t**j for t,z in zip(c,f)]for j in range(4)]
 B8=[cp(c,j)for j in range(8)]+[h]+[[z*t**j for t,z in zip(c,f)]for j in range(5)]+W8p[:1]
 ids=list(range(15));mm=M([[z[i]for i in ids]for z in B8]);nz(mm.det())
 for ww in W8p[1:]:
  wv=sole(mm.transpose(),[ww[i]for i in ids]);zero([d-sum((t*v[i]for t,v in zip(wv,B8)),Z)for i,d in enumerate(ww)],'1e-21')
 # The restricted rows already follow on V7, since the primitive was fixed by seven scalar and four marked moments.
 for v,q in zip(fs,tar):zero([a-s*b for a,b in zip(av(aa,v),q)],'1e-21')
 for v,ww in zip(E7p,W8p):zero(dif(av(aa,v),ww),'1e-21')
 for v in [ds(0,aa),ds(1,aa),dif(ds(2,aa),cd2),dif(ds(3,aa),dd3),dif(lt(ell[0],aa),ee3)]:zero(v,'1e-21')
 for vv in [ds(j,aa)for j in range(4,7)]+[lt(ell[j],aa)for j in range(1,4)]:zero([dot(vv,v)for v in B7],'1e-21')
 B8r=B8;cm=M([v[:15]for v in B8r]);c7=crows+[by[4],ell[1]];hm=M([v[13:]for v in c7]);res=[ds(4,aa),lt(ell[1],aa)]
 qr=[sole(cm,[-dot(q,v)for v in B8r])for q in res];sol=hm.solve(M([[Z]*15]*5+qr)).tolist();sweep=[v for i,ro in enumerate(sol,13)for j,v in enumerate(ro)if i<j]
 zero(sweep,'1e-18')
 for i,ro in enumerate(sol,13):
  for j,t in enumerate(ro):
   if j<=i:aa[i][j]+=t
 for vv in [ds(4,aa),lt(ell[1],aa)]:zero([dot(vv,v)for v in B8],'1e-16')
 for vv in [ds(0,aa),ds(1,aa),dif(ds(2,aa),cd2),dif(ds(3,aa),dd3),dif(lt(ell[0],aa),ee3)]:zero(vv,'1e-16')
 for vv in [ds(j,aa)for j in range(5,7)]+[lt(ell[j],aa)for j in(2,3)]:zero([dot(vv,v)for v in B7],'1e-16')
 for v,ww in zip(E7p,W8p):zero(dif(av(aa,v),ww),'1e-16')
 return c,w,f,h,aa,B6,B7,B8,E7p,W8p,(d12,d23,d45,cm.det(),hm.det(),ga),sweep
