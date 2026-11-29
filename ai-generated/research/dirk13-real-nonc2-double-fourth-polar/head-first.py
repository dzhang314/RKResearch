from polefield import *
t=t0;k=a;e=k*k+3*k+1;dd=5/(6*e);aa=dd*(t+k)
J0=1+6*aa*(t-1);A=1-6*aa+6*dd*t;P0=aa*aa-2*aa*dd*t+4*aa*dd+dd**2*t*t-4*dd**2*t+dd**2-dd;W4=4*P0+dd*A;W5=5*P0+dd*A
y=[z,o,t];g=[z,o/6,t/6+aa*t*(t-1)]
S,pp,K,D,E,U,C=dp(y,g);eq=K*dd**2+D*dd+E;u=-eq[0]/eq[1];g3=pp(u)+dd*S(u);y.append(u);g.append(g3);S,pp,K,D,E,U,C=dp(y,g);x4=1-k
assert not K(x4) and not U[0](x4)
Tlist=[O,O,I];Tv={j:[] for j in (3,4,5)};Qv={j:[]for j in(0,1,2)};ab=[]
def TT(P):return sum((q*v for q,v in zip(Tlist,P.c)),O)
def UU(P):return sum((q*v for q,v in zip(Qlist,P.c)),O)
def pv(x,j):return x**j if j else o
def fit():
 global Tlist,Qlist
 Tlist=[O,O,I]+[inter(ab[:j-1],Tv[j])for j in (3,4,5)if len(Tv[j])==j-1]
 Qlist=[inter(ab[:j+2],Qv[j])for j in(0,1,2)if len(Qv[j])==j+2]
def read(x,sc,hd,rs,rh):
 for j in(3,4,5):
  if len(Tv[j])<j-1:Tv[j].append((rs[j]-sc*x**(j+1)/(j+1))/hd)
  else:assert rs[j]==sc*x**(j+1)/(j+1)+hd*Tlist[j](x)
 for j in(0,1,2):
  if len(Qv[j])<j+2:Qv[j].append(rh[j]/hd)
  else:assert rh[j]==hd*Qlist[j](x)
 ab.append(x);fit()
def addr(x,sc,hd,ww,y0,hh,ddia=0):
 read(x,sc,hd,[sum((w*pv(s,j)for w,s in zip(ww,y0)),z)for j in range(6)],[sum((w*pv(s,j)*h for w,s,h in zip(ww,y0,hh)),z)+ddia*pv(x,j) for j in range(3)])
for n in range(1,4):
 yy=y[:n+1];x=yy[-1];gg=g[n];ww=[card(yy,j).integ()(x)+gg*TT(card(yy,j))(x)for j in range(n+1)]
 addr(x,o,gg,ww,yy,g[:n+1])
# First genuine fourth head-only at x4.
ww=[TT(card(y,j))(x4)for j in range(4)];d4=Qlist[0](x4)-sum((ww0*gg for ww0,gg in zip(ww,g)),z);addr(x4,z,o,ww,y,g,d4)
# Then genuinely pure-scalar (head removed by shear) at the same x4.
yy=y+[x4];ww=[card(yy,j).integ()(x4)for j in range(5)]
for j in range(6):assert sum((w*pv(x,j)for x,w in zip(yy,ww)),z)==x4**(j+1)/(j+1)
tap=-sum((w*h for w,h in zip(ww,g)),z)
for j in range(3):assert sum((w*pv(x,j)*h for w,x,h in zip(ww,yy,g)),z)+tap*pv(x4,j)==0
print('Head-first: the actual vertical followed by the same-clock scalar pays all signed reads.',flush=True)
S5=hull(yy);P=-(Y-x4)*pp;Q=Y-x4;AA=Y*P.integ()-(Y*P).integ();BB=TT(Y*P)-Y*TT(P)+UU(Y*Q)-Y*UU(Q)
LL=TT(P)+UU(Q);K=TT(S5)
rr=(S5.integ()*BB+AA*K)*(P*BB+AA*Q)-S5*(P.integ()*BB**2+AA*LL*BB)
lead=(k-1)*(3*k*k+6*k+1)/(432*k*e**2)
assert not (rr-lead*Y**4*(Y-1)**2*(Y-t)**2*(Y-u)**2*(Y-x4)**6).c
print('Head-first: the degree-16 homogeneous factor and its exact leading coefficient passed.')
