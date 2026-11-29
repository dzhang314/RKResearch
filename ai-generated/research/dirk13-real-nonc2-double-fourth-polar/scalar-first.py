from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk13-eight-plus-nine-ordered-obstruction'))
from calc import *
t=t0;k=a;den=k*k+3*k+1;dd=5/(6*den);aa=dd*(t+k)
J=1+6*aa*(t-1);P0=aa**2-2*aa*dd*t+4*aa*dd+dd**2*t*t-4*dd**2*t+dd**2-dd;A=1-6*aa+6*dd*t;H=dd*t+dd-aa;F=-24*aa**2+24*aa*dd*t-12*aa*dd-2*aa*t+10*aa+2*dd*t*t-2*dd*t+2*dd-1
y=[z,o,t];g=[z,o/6,t/6+aa*t*(t-1)];S,pp,K,D,E,U,C=dp(y,g);eq=K*dd**2+D*dd+E;u=-eq[0]/eq[1];g3=pp(u)+dd*S(u);y.append(u);g.append(g3);S,pp,K,D,E,U,C=dp(y,g);x4=1-k

assert not U[0](x4) and not C[0](x4)
beta=-D(x4)/(2*K(x4));g4=pp(x4)+beta*S(x4);yy=y+[x4];gg=g+[g4]
Tlist=[O,O,I];Tv={k:[]for k in (3,4,5)};Qv={k:[]for k in(0,1,2)};ab=[]
def TT(p0):return sum((v*p1 for v,p1 in zip(p0.c,Tlist)),O)
def UU(p0):return sum((v*p1 for v,p1 in zip(p0.c,Qlist)),O)
pp_=yy;hh=gg
for j in range(1,5):
 xx=pp_[:j+1];x=pp_[j];G=hh[j];ww=[card(xx,i).integ()(x)+G*TT(card(xx,i))(x)for i in range(j+1)]
 for k in(3,4,5):
  if len(Tv[k])<k-1:Tv[k].append((sum((wq*h**k for wq,h in zip(ww,xx)),z)-x**(k+1)/(k+1))/G)
 for k in(0,1,2):
  if len(Qv[k])<k+2:Qv[k].append(sum((wq*G0*(h**k if k else o)for wq,h,G0 in zip(ww,xx,hh)),z)/G)
 ab.append(x);Tlist=[O,O,I]+[inter(ab[:k-1],Tv[k])for k in (3,4,5)if len(Tv[k])==k-1];Qlist=[inter(ab[:k+2],Qv[k])for k in(0,1,2)if len(Qv[k])==k+2]
def pv(x,j):return x**j if j else o
S5=hull(yy);P=-(Y-x4)*pp;Q=Y-x4;AA=Y*P.integ()-(Y*P).integ();BB=TT(Y*P)-Y*TT(P)+UU(Y*Q)-Y*UU(Q)
LL=TT(P)+UU(Q);K5=TT(S5)
assert not K5(x4) and not AA(x4) and not BB(x4) and not LL(x4) and not P.integ()(x4)
# Actual added vertical clock with the earlier regular x4 still present.
tw=[TT(card(yy,j))(x4)for j in range(5)]
for m in range(6):assert sum((w*pv(xx,m)for xx,w in zip(yy,tw)),z)==TT(Y**m)(x4)
diag=Qlist[0](x4)-sum((w*h for w,h in zip(tw,gg)),z)
for m in range(3):assert sum((w*pv(xx,m)*h for xx,w,h in zip(yy,tw,gg)),z)+diag*pv(x4,m)==Qlist[m](x4)
print('Scalar-first: the genuine added vertical observation pays all nine reads including its own diagonal.')
rr=(S5.integ()*BB+AA*K5)*(P*BB+AA*Q)-S5*(P.integ()*BB**2+AA*LL*BB)
k=a;B=5*t*k+5*t+3*k*k-k-2;j=5*t*t+5*t*k-5*t+k*k-2*k+1
assert not (rr* (432*j*den**2) + (k-1)**2*B*Y**4*(Y-1)**2*(Y-t)**2*(Y-u)**2*(Y-x4)**6).c
Hin=(15*k*k+30*k+5)*t**2+(20*k**3+15*k*k-30*k-5)*t+(6*k**4-4*k**3-9*k*k+6*k+1)
assert 10*B*j*K(x4)==-Hin**2 and 6*den*j*D(x4)==(k-1)*Hin
print('Scalar-first: sixth-degree ledger, degree-16 determinant and the separate head-first curve equation passed.')
