
import sympy as s
from sympy.polys.fields import field
from sympy.polys.rings import ring
K,a,r,s0=field('a,r,s0',s.QQ)
P,X=ring('X',K.to_domain())
N=lambda c,d=1:K(c)/d
Z=K.zero;O=K.one
kr=2*(r-2)/(r-1)
b=r*(2*a-1)/(2*(a*(r+1)-r))
h=kr*(X-1)*(X-N(1,2))+3*X-2
D=h*(-a*a/(2*h(a)))
m1=X*X/2+D
rhob=(a*m1(b)-b**3/3)/D(b)
rho=2*X/3+(rhob-2*b/3)*(X-a)/(b-a)
la=-a*m1(b)/(2*(b-a)*D(b))
m2=X**3/3+rho*D
u4=(b*m1(1)-m2(1))/(a*(b-a))
v4=(m2(1)-a*m1(1))/(b*(b-a))
def intp(points):
    out=P.zero
    for j,v in points:
       w=P.one
       for k,_ in points:
          if k!=j:w*= (X-k)/(j-k)
       out+=w*v
    return out
B=intp([(a,a*a/2),(b,(a*a*m1(b)-b**4/4)/D(b)),(O,(u4*a**3+v4*b**3-N(1,4))/D(1))])
T=intp([(a,Z),(b,m1(b)*D(a)/D(b)),(O,(u4*a*D(a)+v4*b*D(b))/D(1))])
def card(nodes,n):
    out=P.one
    for j in nodes:
       if n!=j: out*= (X-j)/(n-j)
    return out
def pool(nodes,mm):
    vals=[]
    for j in nodes:
      q0=card(nodes,j)
      vals.append(sum((co*mm[k] for (k,),co in q0.items()),P.zero if hasattr(mm[0],"ring") else Z))
    return vals
def ms(w,d):
    rh,bh = (rho,B) if w is X else (rho(w),B(w))
    return [w,w*w/2+d,w**3/3+rh*d,w**4/4+bh*d]
def dot(t,u):
    return sum((a*b for a,b in zip(t,u)),Z)
def show(t):
    return s.factor(t.as_expr())
def powv(c,j):return [x**j if j else O for x in c]
c=[Z,a,b,O,O,r]
d=[Z,D(a),D(b),D(1),Z,D(r)]
row1=[[],[a],[b-m1(b)/a,m1(b)/a],[1-u4-v4,u4,v4],pool(c[:4],ms(O,Z))]
m6=pool(c[:4],ms(r,D(r)))
k6=(sum((k*D(j) for k,j in zip(m6[1:],c[1:4])),Z)-la*(r-a)*D(r))/D(1)
row1.append(m6[:3]+[m6[3]-k6,k6])
def W(row,i,x=None):
    return dot(row,powv(c[:i],4))-(c[i] if x is None else x)**5/5
def Zmark(row,i,sig,x=None):
    return dot(row,[t*t*di for t,di in zip(c[:i],d[:i])])-sig*W(row,i,x)
for i in range(1,6):
 row=row1[i]
 assert [dot(row,powv(c[:i],j)) for j in range(4)]==ms(c[i],d[i])
 assert dot(row,d[:i])==la*(c[i]-a)*d[i]
 assert dot(row,[u*v for u,v in zip(c[:i],d[:i])])==T(c[i])*d[i]
W0=W(row1[4],4)
Z0=Zmark(row1[4],4,D.get((2,),Z))
S0=W0*D.get((2,),Z)+Z0
assert S0==-a*a*(r-1)/(24*(a*(r+1)-r))
def Zpaid(row,i,x=None):
    return W0*dot(row,[t*t*di for t,di in zip(c[:i],d[:i])])-S0*W(row,i,x)
Zpoly=intp([(c[i],Zpaid(row1[i],i)/d[i]) for i in [1,2,3,5]])
def can7(dd):
    mm=ms(X,dd)
    B1=(X-1)*D
    old0=(dd*(T-la*(X-a))-sum((z*mm[i] for (i,),z in B1.items()),P.zero))/D.get((0,),Z)
    mm[0]-=old0
    pu=pool([a,b,O,r],mm)
    kp=(sum((k*D(j) for k,j in zip(pu,[a,b,O,r])),P.zero)-la*(X-a)*dd)/D(1)
    return [old0]+pu[:2]+[pu[2]-kp,kp,pu[3]]
raw=can7(D);cl=can7(P.zero)

row1.append([k(r) for k in cl])
c.append(r);d.append(Z)
h0=(X-1)*(X-r)
origin=card([Z,a,b,O,r],Z)
F4=W0*h0*D-S0*X**4-W0*r*D.get((0,),Z)*origin
Lp=F4.get((4,),Z)
assert Lp==-a/(120*(2*a-1))
r8=ms(s0,D(s0))
RHS=D(s0)*(Zpoly(s0)-(1+r)*W0*T(s0)+r*W0*la*(s0-a))-S0*s0**5/5
m48=(RHS-sum((F4.get((j,),Z)*r8[j] for j in range(4)),Z))/Lp
r85=r8+[m48]
pool8=pool([Z,a,b,O,r],r85)
donors=[Z,a,b,O,r]
J0=sum((v*D(x) for x,v in zip(donors[1:],pool8[1:])),Z)-la*(s0-a)*D(s0)
J1=sum((v*x*D(x) for x,v in zip(donors[1:],pool8[1:])),Z)-T(s0)*D(s0)
charge_r=(J1-J0)/(r-1)
charge_p=J0-charge_r
w8=sum((v*x*x*D(x) for x,v in zip(donors[1:],pool8[1:])),Z)-charge_p-r*r*charge_r
def marked(row,i):
    return dot(row,[x*x*v for x,v in zip(c[:i],d[:i])])
wn=[marked(row1[i],i)/S0 for i in range(7)]+[w8/S0]
assert wn[0]==0 and wn[4]==1 and wn[6]==r**3*(6*r*r-15*r+10)
mu=a*(a-N(1,2))/D(a)
assert mu==b*(b-N(1,2))/D(b)
M=intp([(Z,Z),(O,O),(r,wn[6])])
V=intp([(O,(1-wn[3])/D(1)),(r,(wn[6]-wn[5])/D(r))])
def z0(j,i):
 return (wn[i]-M(j)+D(j)*V(j))/(D(j)*(j-1)*(j-r))
vv0=intp([(a,z0(a,1)),(b,z0(b,2))])
def ksign(a0):
 return (s0*(s0-N(1,2))/D(s0)-a0)
coef=(z0(s0,7)-vv0(s0))/ksign(mu)
closed=2*(12*r**3*s0+6*r**3-36*r*r*s0+3*r*r+23*r*s0+r-10*s0+1)/(r-1)
assert coef==closed
assert (X*(X-N(1,2))-mu*D).get((0,),Z)!=0
assert D.get((0,),Z)!=0
print('original kernel coefficient and both clean anchor reads, without any R4(5) divisor: passed',flush=True)
# Compare using canonical amplitude Dstd (actual D is a scalar multiple).
Dstd=(2*X*X*r-4*X*X+3*X-r)/(4*(r-1))
assert D==Dstd*(D.get((0,),Z)/Dstd.get((0,),Z))

b0=N(1,2)
Dold=Dstd
dd0=Dold.get((0,),Z)
def ms0(x,dd):
  return [x,x*x/2+dd,x**3/3+(b0-x/3)*dd,x**4/4+(N(1,4)-x*x/2)*dd]
def mT0(x,dd):
  return -(x-b0)*(x-N(1,4))*dd
def mA0(x,dd):
  return (x-b0)*dd/2

cold=[Z,b0,Z,O,O,r,r]
dold=[Z,Dold(b0),dd0,Dold(1),Z,Dold(r),Z]
Rold=[[],[b0],[-2*dd0,2*dd0],[-N(1,2)-1/(4*dd0),N(3,2),1/(4*dd0)],
   [N(1,6)-1/(24*dd0),N(2,3),1/(24*dd0),N(1,6)]]
def rowold(x,dd,n):
  mm=ms0(x,dd)
  if n==5:
   p=pool([Z,b0,O],mm[:3])
   add=Z
  else:
   p=pool([Z,b0,O,r],mm)
   add=p[3]
  tap1=(mT0(x,dd)-p[1]*b0*Dold(b0)-add*r*Dold(r))/Dold(1)
  tap0=(mA0(x,dd)-p[1]*Dold(b0)-tap1*Dold(1)-add*Dold(r))/dd0
  return [p[0]-tap0,p[1],tap0,tap1,p[2]-tap1]+([add] if n==6 else [])
Rold.append(rowold(r,Dold(r),5))
Rold.append(rowold(r,Z,6))
def wold(row,i):
  return dot(row,powv(cold[:i],4))-cold[i]**5/5
old=[wold(row,i) for i,row in enumerate(Rold)]
assert old[4]==N(1,120)
assert old[6]/old[4]==wn[6]
ms8=ms0(s0,Dold(s0))
q8=pool([Z,b0,O,r],ms8)
old_s=dot(q8,[Z,b0**4,O,r**4])-s0**5/5
wo=[120*z for z in old]+[120*old_s]
Pold=intp([(Z,-wo[2]/Dold.get((0,),Z)),(O,(1-wo[3])/Dold(1)),(r,(wo[6]-wo[5])/Dold(r))])
def V_old(z,wi):
   return (wi-M(z)+Dold(z)*Pold(z))/(Dold(z)*z*(z-1)*(z-r))
coldV=(V_old(s0,wo[7])-V_old(b0,wo[1]))*Dold(s0)/(s0-b0)
assert coldV==closed
print('same scalar/model kernel for the guarded old-zero comparison: passed',flush=True)
