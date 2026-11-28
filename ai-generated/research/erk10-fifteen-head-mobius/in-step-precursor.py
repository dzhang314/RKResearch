#!/usr/bin/env python3
"""Exact in-step precursor, paying splits and host but not complete order conditions."""
import sys
sys.path.insert(0,sys.argv[2])
from inverse_chart import *
import json
from pathlib import Path
def deriv(Q):return [j*v for j,v in enumerate(Q) if j]
def div1(P,x):
 p=list(P);a=[0]*(len(p)-1)
 for j in range(len(p)-1,0,-1):
  a[j-1]=p[j];p[j-1]+=x*a[j-1]
 return p[0],a
def quartic_new(H,X,Y,V=None):
 """At X, tangent (optionally through a second point), or order-2 osculate."""
 assert len(H)==5 and val(H,X)==Y*Y and Y
 h=deriv(H);p1=val(h,X)/(2*Y)
 if V is None:
  p2=(val(deriv(h),X)/2-p1*p1)/(2*Y)
  Z=[X,X,X]
 else:
  a,b=V
  assert a!=X and val(H,a)==b*b
  p2=(b-Y-p1*(a-X))/(a-X)**2
  Z=[X,X,a]
 q=add([Y],add(scale(nodes([X]),p1),scale(nodes([X,X]),p2)))
 p=add(H,scale(mul(q,q),-1))
 for x in Z:
  r,p=div1(p,x);assert not r
 require(len(p)==2 and p[1],"leading_chord")
 x=-p[0]/p[1]
 return x,val(q,x)

def at_chord(H, trip):
 xs=[u for u,v in trip]
 US=set(trip)
 if len(US)==1:return quartic_new(H,*trip[0])
 if len(US)==2:
  p=next(z for z in US if trip.count(z)==2)
  q=next(z for z in US if z!=p)
  require(p[0]!=q[0],"opposite_sheet")
  return quartic_new(H,*p,V=q)
 require(len(set(xs))==3,"opposite_sheet")
 q=[F(0)]
 for i,(x,y) in enumerate(trip):
  rs=[xx for j,xx in enumerate(xs) if i!=j]
  q=add(q,scale(nodes(rs),y/((x-rs[0])*(x-rs[1]))))
 pp=add(H,scale(mul(q,q),-1))
 for x in xs:
  p,pp=div1(pp,x);assert not p
 require(len(pp)==2 and pp[1],"leading_chord")
 w=-pp[0]/pp[1];v=val(q,w)
 assert v*v==val(H,w)
 return w,v

def Ustep(H,A,B,Q):
 return at_chord(H,[A,A,at_chord(H,[A,B,Q])])

def shift_orbit(H,A,B,n):
 D=[A,B]
 for i in range(2,n+1):
  try:q=Ustep(H,A,B,D[-1])
  except Reject:break
  D.append(q)
 return D

def prep(c,f):
 def frame(t):
  P=[t,-c+(delta(c)-1)*t/c,F(1)]
  U,W,kb,lb,k1,l1,Ks=setup(c,P,f)
  return [Ks[2][j]-(c/2)*Ks[1][j]for j in range(1,4)]
 A=frame(F(0));B=[b-a for a,b in zip(A,frame(F(1)))]
 Num=[F(0),c,-F(1)];Den=[F(1),(delta(c)-1)/c]
 Forms=[add(scale(Den,a),scale(Num,b))for a,b in zip(A,B)]
 H=add(mul(Forms[1],Forms[1]),scale(mul(Forms[0],Forms[2]),-4))
 a=(F(0),sqrtq(H[0]));b=(c,sqrtq(val(H,c)))
 return frame,H,a,b,Num,Den


def produce():
 c=F(1,2);f=F(22,39)
 frame,H,A,B,Nu,De=prep(c,f)
 d,v=Ustep(H,A,B,B)
 den=val(De,d)
 t=val(Nu,d)/den;e=t/d
 d,e=sorted([d,e])
 assert (d,e)==(F(898439421503,1206713224318),F(1180331237376,1462223053249))
 G=frame(t);sq=v/den
 assert sq*sq==G[1]**2-4*G[0]*G[2]
 r0=(-G[1]-sq)/(2*G[2]);r1=(-G[1]+sq)/(2*G[2])
 P=[t,-c+(delta(c)-1)*t/c,1]
 U,W,kb,lb,k1,l1,Ks=setup(c,P,f)
 J0,J1,J2=[x[0] for x in Ks]
 assert J2==c*J1/2 and J1
 g0=[Ks[2][j]-c*Ks[1][j]/2 for j in range(1,4)]
 gp=[Ks[0][j]-J0*Ks[1][j]/J1 for j in range(1,4)]
 om=add(scale(gp,c/2),scale(g0,-J0/J1))
 Q=add(mul(om,om),scale(mul(g0,gp),4))
 A=(r0,val(om,r0));B=(r1,val(om,r1))
 RR,w=Ustep(Q,A,B,Ustep(Q,A,B,B))
 D=val(gp,RR);p=-val(g0,RR)/D
 ss=c/2+J0*p/J1
 a,b=sorted([(ss+w/D)/2,(ss-w/D)/2])
 assert p==a*b and p
 assert all(0<x<1 for x in (c,d,e,f,RR,a,b))
 assert distinct([0,1,c,d,e,f,RR,a,b])
 Hs=[Ks[0][j]*p-Ks[1][j]*ss+Ks[2][j] for j in range(4)]
 assert Hs[0]==0 and val(Hs,RR)==0
 lam=-val(U,RR)/val(W,RR);assert lam
 k=kb+lam*k1;l=lb+lam*l1
 assert k+l
 assert k*Hs[3]-l*(Hs[2]+RR*Hs[3])<0
 UL=add(U,scale(W,lam))
 B1=UL[2]+RR;B0=UL[1]+RR*B1
 assert UL[0]+RR*B0==0
 dd=B1*B1-4*B0
 assert dd>0 and -2<B1<0 and B0>0 and 1+B1+B0>0
 assert sqrtq(dd) is None
 assert F(452,1000)<RR<F(453,1000)
 assert F(93,1000)<a<F(94,1000) and F(371,1000)<b<F(372,1000)
 output=dict(c=c,f=f,d=d,e=e,a=a,b=b,R=RR,
             payment=dict(inner_split=True,head_split=True,host_root=True,
               late_real_in_step=True,cofactor_zero=False,late_rational_split=False,
               full_tableau=False))
 print(json.dumps(output,default=str,separators=(",",":")))
if __name__=="__main__":produce()
