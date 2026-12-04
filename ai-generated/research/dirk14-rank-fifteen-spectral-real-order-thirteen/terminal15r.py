from inlet import *
from math import prod
D=ad.D
r17=zz[4]+A('.002');anc=first+[r9,r10,r11]
def jet(v,js=True):
 ad.width=4
 y,z,x0,x2=[D(x,[O if i==j else Z for i in range(4)]if js else None)for j,x in enumerate(v)]
 v4=ad.fit(zz,[-qm(t)**3/(prod((D(t)-a for a in anc+[y,z]),start=D(O))*om(t)*pm.derivative()(t))for t in zz])
 kg=-pm(r17)/ad.pp(v4,r17)
 qa=lambda t:ad.pp(pm.coeffs(),t)+kg*ad.pp(v4,t)
 ff=lambda t:ad.pp(pm.coeffs(),t)/ad.pp(qm.coeffs(),t)
 ts=[D(r17),y,z];ys=[D(O)-t for t in ts];fs=[ff(t)for t in ts]
 b0=ad.lin([[a,a**2,a**3]for a in ys],fs)
 rj=[sum((co*a**(j+2)/(j+2)for j,co in enumerate(b0)),D(Z))/f for a,f in zip(ys,fs)]
 f0=(rj[1]-rj[0])*(ys[2]-ys[0])-(rj[2]-rj[0])*(ys[1]-ys[0])
 ts=[x0,x2]+ts;ys=[D(O)-t for t in ts];fs=[ff(t)for t in ts]
 cs=ad.lin([[a**2,a**3,a**4,b,b*a]for a,b in zip(ys,fs)],[-a for a in ys])
 k=[D(O)]+cs[:3]
 f1=sum((sum((co*a**(j+2)/(j+2)for j,co in enumerate(k)),D(Z))/(f*prod((t-th for i,th in enumerate(ts)if i!=j),start=D(O)))for j,(a,t,f)in enumerate(zip(ys,ts,fs))),D(Z))
 ans=[f0,f1,qa(x0),qa(x2)];return [q.v for q in ans],M([q.d for q in ans])if js else None
def ctr():
 vv=list(map(A,['.5649315050432527','.8512799787194671','.17312840466376467','.3298521915766735']))
 for i in range(8):
  f,j=jet(vv);d=sole(j,f);vv=[(v-t).mid()for v,t in zip(vv,d)]
 f,j=jet(vv);cr=M([[v.mid()for v in row]for row in j.tolist()]).inv();box=[v+A(0,A('1e-82'))for v in vv];m=cr*M([[v]for v in f]);op=M([[O if i==j else Z for j in range(4)]for i in range(4)])-cr*jet(box)[1]
 disp=max(abs(v).upper()for v in m);norm=max(sum(abs(v).upper()for v in row)for row in op.tolist());assert disp<A('1e-83') and norm<A('1e-42') and 0 not in j.det(),(disp,norm,j.det())
 return box,(disp,norm,j.det())
(r18,r19,v0,v2),cert2=ctr()
anchors=anc+[r18,r19];hd=hull0(anchors);delta=fit0(zz,[-qm(t)**3/nz(om(t)*pm.derivative()(t)*hd(t))for t in zz]);kap=-pm(r17)/nz(delta(r17));Q5=pm+kap*delta
def rf(p,s,r):
 a=A(s)-A(r);b=A(s)+A(r);d=p(a)>0;assert d!=(p(b)>0)
 for _ in range(450):
  x=(a+b)/2;f=p(x)
  if 0 in f:break
  if d==(f>0):a=x
  else:b=x
 w=a.union(b);assert w.rad()<A('1e-60');return w
v1=rf(Q5,'.82188884719','.000004');v3=rf(Q5,'.93068715694','.000004');fresh=[v0,v2,v1,v3];roughcl=anchors+[r17]+fresh
