from basis15 import *
from itertools import product
sc=A('.75');pencil0=pencil(sc)
mu=root(pencil0[0],'.06322793262','.000001')
pm,qm=at(sc,mu,pencil0);cs0=[Z,sc,mu,O]
zz=[root(pm,v,'.0001')for v in ('.2011','.3888','.5911','.8276','.9399')]
T=hull0(cs0)*pm;HT=P([sum((T[j]/(j-i)for j in range(i+1,len(T.coeffs()))),Z)for i in range(9)])
cv=lambda z:z*HT(sc)/nz(sc*HT(z))
om=lambda z:HT(z)/nz(T.derivative()(z))
def gbr(a):
 n=cmpx(pm,sc);d=sc**4*cmpx(qm,sc);r=n(a)/nz(d(a));eg=EE(a,r);wa=WW(a,r,B);sg=wa[0]/nz(eg[0]);bb=[t+(sg*y-v)/nz(r*K3(a))*K3 for t,y,v in zip(B,eg,wa)]
 er=[d*t+n*v for t,v in zip(Ps,Qs)];wr=[d*t+n*v for t,v in zip(JP,bb)];det=sum((v*y for v,y in zip(eg,cr(er,wr))),P([]))
 return det,bb
a=A('.12');pol,BB=gbr(a);b=root(pol,'.76877399195352','.0000001')
first=[sc*(1-u),sc*u,sc,sc*a,sc*b];B5=hull0(first)
seven=[Z,sc]+zz;bas=[hull0(seven[:i]+seven[i+1:])for i in range(2,7)];ip=[v.integral()*(O/nz(v(t)))for v,t in zip(bas,zz)]
J=[[v(t)-cv(t)*v(sc)for v in ip]for t in zz]
L=[qm(t)**2/nz(B5(t)*pm.derivative()(t))for t in zz];R=[B5(t)/nz(qm(t))for t in zz]
def couple(ab):
 aa,bb=ab
 q=[t*t+aa*t+bb for t in zz];z=[sum((L[i]*J[i][j]*R[j]*q[j]/nz(q[i])for i in range(5)),Z)for j in range(5)]
 dy=[[sum((L[i]*J[i][j]*R[j]*q[j]/nz(q[i])*((zz[j]if k==0 else O)/q[j]-(zz[i]if k==0 else O)/q[i])for i in range(5)),Z)for j in range(5)]for k in range(2)]
 return [sum((vv*t**k for vv,t in zip(z,zz)),Z)for k in range(2)],M([[sum((vv*t**k for vv,t in zip(rr,zz)),Z)for rr in dy]for k in range(2)])
def cent():
 x0=A('.25039942589867487');x1=A('.40699856809477625');ab=[-(x0+x1),x0*x1]
 for i in range(8):
  f,j=couple(ab);de=sole(j,f);ab=[(a-b).mid()for a,b in zip(ab,de)]
 cr=M([[a.mid()for a in row]for row in couple(ab)[1].tolist()]).inv()
 mid=couple(ab);disp=cr*M([[y]for y in mid[0]])
 box=[q+A(0,A('1e-145'))for q in ab];j=couple(box)[1];aux=M([[O,Z],[Z,O]])-cr*j
 mxd=max(sum(abs(z).upper()for z in line)for line in aux.tolist());mxq=max(abs(z).upper()for z in disp)
 assert mxd<A('1e-65') and mxq<A('1e-180')and 0 not in mid[1].det()
 dv=(box[0]**2-4*box[1]).sqrt();return [(-box[0]-dv)/2,(-box[0]+dv)/2],(mxd,mxq,mid[1].det())
(r9,r10),cert=cent();B6=B5*(X-r9);invB=[O/nz(B6(t))for t in zz]
def pr(T):
 return fit0(seven,[Z,Z]+[B6(t)*T(t)/nz(qm(t))for t in zz])
ins=[pr(X**j)for j in range(3)];intp=[k.integral()for k in ins]
outs=[fit0(zz,[qm(t)**2*iv*(jp(t)-cv(t)*jp(sc))for t,iv in zip(zz,invB)])for jp in intp]
gate=outs[2]-(X+r10)*outs[1]+r10*X*outs[0]
def root2(q,t,rad,rep=370):
 a=A(str(t))-A(rad);b=A(str(t))+A(rad);sg=q(a)>0
 assert(sg and q(b)<0)or(q(a)<0 and q(b)>0),(a,b)
 for i in range(rep):
  m=(a+b)/2;v=q(m)
  if 0 in v:break
  if(v>0)==sg:a=m
  else:b=m
 z=a.union(b);assert z.rad()<A('1e-82'),z;return z
r11=root2(gate,'.45549142208','.000001')
