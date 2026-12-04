from arithmetic import *
from types import SimpleNamespace
from math import prod
s=A('0.923664805205');u=(5-A(5).sqrt())/10;l=5*O/24
c0=[Z,u,1-u,u,O,O];w0=[O/12,l,5*O/12,5*O/12-l,O/12]
b0=[[Z],[u/2,u/2],[u/6,-(7*u-5)/6,O/6],
 [(36*l*u+5*u-5)/(6*(12*l-5)),(72*l*u-36*l-15*u+10)/(6*(12*l-5)),-5*(7*u-2)/(6*(12*l-5)),-(u-1)/2],
 [O/6,-(36*l*u-36*l-20*u+15)/6,-5*(u-1)/6,(12*l-5)*(u-1)/2,Z],w0+[Z]]
c0=[s*t for t in c0];Ao=[[s*t for t in rr]for rr in b0]
oldh=[dot(rr,[t*t for t in c0])-t**3/3 for rr,t in zip(Ao,c0)];oldf=[dot(rr,oldh)for rr in Ao]
g=SimpleNamespace(c=c0,Ao=Ao,h=oldh,f=oldf,I=lambda p:p.integral()(O))
leg=[P([O]),2*X-1]
for j in range(1,8):leg.append(((2*j+1)*(2*X-1)*leg[j]-j*leg[j-1])*(O/(j+1)))
aa=sole(M([[leg[j](t)for j in (6,7)]for t in(Z,s)]),[-leg[8](t)for t in(Z,s)])
T0=leg[8]+aa[0]*leg[6]+aa[1]*leg[7]
rts=[bis(T0,*p)for p in [('.062','.065'),('.200','.203'),('.389','.392'),('.595','.598'),('.784','.787'),('.989','.992')]]
rootsT=[Z]+rts[:5]+[s,rts[5]];measured=[Z,s,rts[0],rts[3]];unused=[rts[i]for i in(1,2,4,5)]
H_0=P([sum((T0[j]/(j-i)for j in range(i+1,T0.degree()+1)),Z)for i in range(T0.degree())])
M4=hull0(measured);Kphys=divmod(T0,M4)[0];Ky=pcompose(Kphys,1-X);Ty=pcompose(T0,1-X)
yold=list(map(A,['.18853622672','.795513435311','.618625735281','-.013902978164','0']))
A0=A('-3.69784501055');A1=A('-4.85387885317')
def thermal(v):
 ys=yold[1:4];hs=[A0,A1,v];p=fit0([Z]+ys,[Z]+hs);return M([[h,h*y,p.integral()(y)]for y,h in zip(ys,hs)]).det()
Hbase=[A('-15.53034'),A0,A1,bis(thermal,'34.5','34.7'),Z]
ast=A(405);gain=A('0.9148261486922721')
F3=fit0(unused,[-O/nz(H_0(t))for t in unused]);B4=hull0(unused)
