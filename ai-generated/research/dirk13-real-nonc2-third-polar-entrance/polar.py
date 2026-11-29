import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk13-eight-plus-nine-ordered-obstruction'))
from calc import *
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
D=t*t+12*t*a-t-6*a+1; U=12*t*a+t-6*a+1
assert u*D==t*U and 2*J0*K[1]==D and 2*J0*K[0]==-t*U
print('Exact third polar ordinate and unique linear pivot passed.')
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
dt=t*t-4*t+1; x4=-t*(t+1)/dt
assert not (R-S**2*Y**2*(Y-u)**2*(Y-x4)**2*R[12]).c
assert R[12]*200*J0*(t-2)**2*(2*t-1)**2==D*dt**2
print('Fourth scalar/head eliminant is the squared forced-clock gate.')
G=C(x4)/H(x4);diag=(A0(x4)+G*K(x4))/S(x4)
ww=[card(xarr,i).integ()(x4)+G*T(card(xarr,i))(x4)-diag*card(xarr,i)(x4)for i in range(3)]
tap=G*Qlist[0](x4)-dots(ww,0,g)-diag*G
Tvals[5].append((dots(ww,5)+diag*x4**5-x4**6/6)/G);Qvals[2].append((dots(ww,2,g)+diag*G*x4**2+tap*u**2)/G);ab.append(x4);fits(); y=xarr+[x4];gg=g+[G]
S=hull(y);K=T(S);A0=S.integ(); H=T(Y*S)-Y*K; C=Y*A0-(Y*S).integ()
p1=inter(y,[(x-u)*v for x,v in zip(y,gg)]);p2=inter(y,[x*(x-u)*v for x,v in zip(y,gg)])
k=certdiv(Y*p1-p2,S);L1=Qlist[1]-u*Qlist[0]-T(p1);L2=Qlist[2]-u*Qlist[1]-T(p2)
U2=k*K-L2+Y*L1;C2=Y*p1.integ()-p2.integ()-k*A0
V=C*U2-C2*H
assert not (V-Y**3*(Y-1)*(Y-t)*(Y-u)*(Y-x4)**3*V[9]).c
assert V[9]*60*(t-2)*(2*t-1)*(5*t*t-14*t+5)==dt**2
assert 5*J0*dt*(5*t*t-14*t+5)*H(z)==U*(t+1)**2*t**3
assert 10*dt*(H(o)+K(o)/3)==2*t**3
assert 5*J0*dt*(H(t)/t+K(t)/3)==t**3
assert 10*J0*dt**2*K(x4)==-3*(t+1)*(J0+t)*(t*t-3*t+1)*t**2
print('Fifth factor and all generic fresh-site exclusions passed.')
import sympy as sy
tt,aa=sy.symbols('t a')
def ss(f):return sy.sympify(str(f).replace('^','**'))
def largest(f):return max((pp for pp,ee in f.n.factor()[1]),key=lambda q:q.total_degree())
p0=ss(largest(C(u)));pu=ss(largest(C2(u)))
assert sy.cancel(ss(C(u).n)/ss(C(u).b)+p0*ss(U.n)**3*tt**5/(60*(tt**2-4*tt+1)*ss(D.n)**6))==0
assert sy.cancel(ss(C2(u).n)/ss(C2(u).b)-ss(J0.n)*pu*ss(U.n)**3*tt**5/(120*(tt**2-4*tt+1)*ss(D.n)**6))==0
res=sy.factor(sy.resultant(p0,pu,aa))
assert sy.expand(res+9331200*tt**6*(tt-2)**6*(tt+1)*(2*tt-1)**6*(tt**2-4*tt+1)**2*(tt**2-3*tt+1)**2*(7*tt**2-22*tt+7))==0
gb=sy.groebner([7*tt**2-22*tt+7,p0,pu],aa,tt,domain=sy.QQ);assert gb.reduce(ss((x4-u).n))[1]==0
print('Both return-to-polar-clock core factors force a forbidden pivot or u=x4.')
