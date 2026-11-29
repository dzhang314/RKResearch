from qfield import *
t=t0
xarr=[z,o,t];g=[z,o/6,t/6+a*t*(t-1)];J0=1+6*a*(t-1)
Tlist=[O,O,I];Tvals={k:[] for k in (3,4,5)};Qvals={k:[]for k in (0,1,2)}
def T(poly):return sum((v*p0 for v,p0 in zip(poly.c,Tlist)),O)
def pv(x,k):return x**k if k else o
def fits():
 global Tlist,Qlist
 Tlist=[O,O,I]+[inter(ab[:k-1],Tvals[k])for k in (3,4,5)if len(Tvals[k])==k-1]
 Qlist=[inter(ab[:k+2],Qvals[k])for k in (0,1,2)if len(Qvals[k])==k+2]
def addfit(x,gg,powers,heads):
 for k in (3,4,5):
  if len(Tvals[k])<k-1:Tvals[k].append((powers[k]-x**(k+1)/(k+1))/gg)
 for k in (0,1,2):
  if len(Qvals[k])<k+2:Qvals[k].append(heads[k]/gg)
ab=[]
for j in (1,2):
 y=xarr[:j+1];x=y[-1];gg=g[j];ww=[card(y,i).integ()(x)+gg*T(card(y,i))(x)for i in range(j+1)]
 addfit(x,gg,[sum((W*pv(h,k)for W,h in zip(ww,y)),z)for k in range(6)],[sum((W*pv(h,k)*v for W,h,v in zip(ww,y,g)),z)for k in range(3)]);ab.append(x);fits()
S=hull(xarr);K=T(S);u=-K[0]/K[1]
w0=[card(xarr,i)[2]for i in range(3)]
def dots(w,j,v=None):
 if v is None:v=[o]*len(w)
 return sum((ww*vv*pv(x,k=j)for ww,vv,x in zip(w,v,xarr)),z)
d33=Qlist[0](u)-dots(w0,0,g)
for k in (3,4,5):
 sct=dots(w0,k)
 if k==3:assert sct==Tlist[k](u)
 else:Tvals[k].append(sct)
for k in (0,1,2):
 hct=dots(w0,k,g)+d33*pv(u,k)
 if k==0:assert hct==Qlist[0](u)
 else:Qvals[k].append(hct)
ab.append(u);fits()
q=inter(xarr,[(x-u)*gg for x,gg in zip(xarr,g)])
K=T(S);A0=S.integ(); H=T(Y*S)-Y*K; C=Y*A0-(Y*S).integ()
L=Qlist[1]-u*Qlist[0]-T(q);M=q.integ()
# d*S=JS+G K; d*((X-u)G−q)=G L−Jq ; G H=C
R=(A0*H+C*K)*((Y-u)*C-q*H)-S*(C*L*H-M*H**2)
dt=t*t-4*t+1; x4=t+1
assert u!=x4
G=J0*(5*t*t-14*t+5)*t**2*(t+1)**2/(6*(J0+t)*dt**3)
D=t*t+12*t*a-t-6*a+1;U=12*t*a+t-6*a+1
q4=K(x4)*(x4-u)
l4=A0(x4)*(x4-u)-K(x4)*q(x4)-S(x4)*L(x4)
m4=S(x4)*M(x4)-A0(x4)*q(x4)
assert 2*J0*q4==D*(x4-u)**2 and l4*l4==4*q4*m4
assert q4*G**2+l4*G+m4==0 and 6*(J0+t)*G==-5*t*J0
print('Fourth nonzero head is the unique double root; its quadratic leading guard and literal value passed.')
diag=(A0(x4)+G*K(x4))/S(x4)
ww=[card(xarr,i).integ()(x4)+G*T(card(xarr,i))(x4)-diag*card(xarr,i)(x4)for i in range(3)]
tap=G*Qlist[0](x4)-dots(ww,0,g)-diag*G
Tvals[5].append((dots(ww,5)+diag*x4**5-x4**6/6)/G);Qvals[2].append((dots(ww,2,g)+diag*G*x4**2+tap*u**2)/G);ab.append(x4);fits(); y=xarr+[x4];gg=g+[G]
S=hull(y);K=T(S);A0=S.integ(); H=T(Y*S)-Y*K; C=Y*A0-(Y*S).integ()
p1=inter(y,[(x-u)*v for x,v in zip(y,gg)]);p2=inter(y,[x*(x-u)*v for x,v in zip(y,gg)])
k=certdiv(Y*p1-p2,S);L1=Qlist[1]-u*Qlist[0]-T(p1);L2=Qlist[2]-u*Qlist[1]-T(p2)
U2=k*K-L2+Y*L1;C2=Y*p1.integ()-p2.integ()-k*A0
V=C*U2-C2*H
assert not (V-Y**3*(Y-1)*(Y-t)*(Y-u)*(Y-x4)**3*V[9]).c
assert 60*(t-2)*(2*t-1)*(5*t*t-14*t+5)*V[9]==dt**2
assert C(u)*D**6*30==(55-144*t)*U**3*(J0+t)**3
assert (55-144*t)*(55-144*(3-t))==1
assert not K(x4) and not H(x4) and not U2(x4)
# Retain an actual independent vertical read at x4. Solve the scalar reads on
# the four earlier scalar locations and both independent head taps separately.
wv=[T(card(y,i))(x4)for i in range(4)]
for j in range(6): assert sum((ww*pv(x,j)for x,ww in zip(y,wv)),z)==T(Y**j)(x4)
qh=[Qlist[j](x4)-sum((ww*pv(x,j)*vv for x,ww,vv in zip(y,wv,gg)),z)for j in range(3)]
du=(qh[1]-x4*qh[0])/(u-x4);dx=qh[0]-du
assert du*u**2+dx*x4**2==qh[2]
print('Actual fifth vertical pays all nine reads; extra head column is kept at the sixth site.')
pm=inter(y,[(x-u)*(x-x4)*v for x,v in zip(y,gg)]);lm=Qlist[2]-(u+x4)*Qlist[1]+(u*x4)*Qlist[0]-T(pm)
rr=(A0*H+C*K)*((Y-u)*(Y-x4)*C-pm*H)-S*(C*lm*H-pm.integ()*H**2)
lead=D/(60*J0)
assert not (rr-lead*Y**4*(Y-1)**2*(Y-t)**2*(Y-u)**2*(Y-x4)**6).c
assert not lm(u)
print('Sixth homogeneous gate: the sixteen-degree polynomial is exactly D/(60J0) times the stated squared-site factors.')
print('A scalar return at u gives C(u)=(55−144t)U³(J0+t)³/(30D⁶); its quadratic-field norm factor is one.')
# Independent domain sanity checks at the two real embeddings. Algebra above
# is the exact quotient-field proof; these cuts merely document their signs.
from fractions import Fraction as F
def pol(x):return x*x-3*x+1
assert pol(F(3,8))*pol(F(2,5))<0 and pol(F(13,5))*pol(F(21,8))<0
print('Both real roots occur, in (3/8,2/5) and (13/5,21/8); no square-root sign was chosen in the identities.')
