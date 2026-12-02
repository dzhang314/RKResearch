"""Audit actual rank from the four fifth moment rows; variable clocks symbolic."""
from sympy import QQ,factor
from sympy.polys.fields import field
from polys import ar
F,h,R,s,u,t=field('h,R,s,u,t',QQ)
q=lambda x=0,y=1:F.domain.convert(x)/F.domain.convert(y)*F.one
mul,add,nd,ev,ip,J,dv=ar(q)
o,z=q(1),q()
M=[z,(h+q(1,2))/(h*R),o,h*R/(h+q(1,3))]
for k in [1,2]:
 M.append(((q(1,k+2)+h*(1+R))*M[k+2]-h*R*M[k+1])/(q(1,k+3)+h))
def I(P,k=0):return sum(a*M[i+k]for i,a in enumerate(P))
Ds=M[3]/2-M[4]/3-R*(M[2]/2-M[3]/3)
As=M[4]/3-M[5]/4-R*(M[3]/3-M[4]/4)
C=nd([o,R]);B=[I(C,i+1)for i in range(3)]
print('D0',factor(Ds.as_expr()))
print('A0',factor(As.as_expr()))
print('B',*[factor(a.as_expr())for a in B])
L= B[1]*Ds-B[0]*As
C0=B[1]*As-B[2]*Ds
Qpoly=6*R*R*h*h-24*R*h*h-6*R*h+20*h*h+9*h+1
D0=2*(3*h+1)**2*(4*h+1)**2*(5*h+1)
assert L==-R*R*h*Qpoly/D0
assert C0==R**3*h*Qpoly/D0
print('actual t gate linear slope',factor(L.as_expr()))
print('actual t gate constant',factor(C0.as_expr()))
if L:
 t0=-C0/L
 print('t local',factor(t0.as_expr()))
 gs,gu,gt=[I(nd(v for j,v in enumerate([o,s,u,t0,R])if i!=j),1) for i in (1,2,3)]
 numerator=(s-u)*gs*gu+(u-t0)*gu*gt+(t0-s)*gt*gs
 print('actual sut donor cleared rank',factor(numerator.as_expr()))
gs,gu,gt=[I(nd(v for j,v in enumerate([o,s,u,t,R])if i!=j),1) for i in (1,2,3)]
num=(s-u)*gs*gu+(u-t)*gu*gt+(t-s)*gt*gs
assert num==R*R*(h+1)*(s-t)*(s-u)*(t-u)*Qpoly/D0
print('unspecialized cleared rank divided factors:',factor(num.as_expr()))
for h0,ma in [(q(0),[z,o,z,z,z,z]),(q(-1,3),[z,z,z,o,4*R,10*R*R]),
              (q(-1,4),[z,z,z,z,o,5*R]),(q(-1,5),[z,z,z,z,z,o])]:
 M=ma
 Ds=M[3]/2-M[4]/3-R*(M[2]/2-M[3]/3)
 As=M[4]/3-M[5]/4-R*(M[3]/3-M[4]/4)
 B=[I(C,i+1)for i in range(3)]
 L=B[1]*Ds-B[0]*As;C0=B[1]*As-B[2]*Ds
 GS,GU,GT=[I(nd(v for j,v in enumerate([o,s,u,t,R])if i!=j),1) for i in (1,2,3)]
 N=(s-u)*GS*GU+(u-t)*GU*GT+(t-s)*GT*GS
 S=(s-t)*(s-u)*(t-u)
 target={q(0):(z,z),q(-1,3):((R-t)*(3*R*R-3*R+1)/2,-S*(3*R*R-3*R+1)),
         q(-1,4):((R-t)/3,-S),q(-1,5):(z,z)}[h0]
 assert (L*t+C0,N)==target
 print('exception eta',h0,'t gate',factor((L*t+C0).as_expr()),'rank',factor(N.as_expr()))
