"""No beta division: fourth-row scalar mass may be zero."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk13-eight-plus-nine-ordered-obstruction'))
from calc import *
def gate(t,aa,dd,exceptional):
 J0=1+6*aa*(t-1);A=1-6*aa+6*dd*t;H=dd*t+dd-aa
 F=-24*aa**2+24*aa*dd*t-12*aa*dd-2*aa*t+10*aa+2*dd*t*t-2*dd*t+2*dd-1
 P0=aa**2-2*aa*dd*t+4*aa*dd+dd**2*t*t-4*dd**2*t+dd**2-dd
 W4,W5,W6=[j*P0+dd*A for j in (4,5,6)]
 y=[z,o,t];g=[z,o/6,t/6+aa*t*(t-1)]
 S,pp,K,D,E,U,C=dp(y,g);ee=K*dd**2+D*dd+E;u=-ee[0]/ee[1];g3=pp(u)+dd*S(u);y.append(u);g.append(g3)
 S,pp,K,D,E,U,C=dp(y,g);x4=-A*H/(6*P0)
 if exceptional:
  assert not W6 and not C[0](x4) and not U[0](x4)
  assert D(x4)**2==4*K(x4)*E(x4)
  eps=-D(x4)/(2*E(x4))
 else:
  eps=U[0](x4)/C[0](x4)
 ww4=S(x4)+eps*pp(x4)
 Tlist=[O,O,I];tv={j:[]for j in (3,4,5)};qv={j:[]for j in(0,1,2)};ab=[]
 def T(P):return sum((q*b for q,b in zip(Tlist,P.c)),O)
 def U0(P):return sum((q*b for q,b in zip(Qlist,P.c)),O)
 def pv(x,j):return x**j if j else o
 def read(x,v,h,scalar,head):
  nonlocal Tlist,Qlist
  for j in (3,4,5):
   if len(tv[j])<j-1:tv[j].append((scalar[j]-v*x**(j+1)/(j+1))/h)
   else:assert scalar[j]==v*x**(j+1)/(j+1)+h*Tlist[j](x)
  for j in (0,1,2):
   if len(qv[j])<j+2:qv[j].append(head[j]/h)
   else:assert head[j]==h*Qlist[j](x)
  ab.append(x)
  Tlist=[O,O,I]+[inter(ab[:j-1],tv[j])for j in(3,4,5)if len(tv[j])==j-1]
  Qlist=[inter(ab[:j+2],qv[j])for j in(0,1,2)if len(qv[j])==j+2]
 Qlist=[]
 for i in range(1,4):
  yy=y[:i+1];gg=g[:i+1];x=yy[-1];h=gg[-1]
  taps=[card(yy,j).integ()(x)+h*T(card(yy,j))(x)for j in range(i+1)]
  read(x,o,h,[sum((w*pv(xx,j)for w,xx in zip(taps,yy)),z)for j in range(6)],[sum((w*pv(xx,j)*vv for w,xx,vv in zip(taps,yy,gg)),z)for j in range(3)])
 # This normalization is finite at eps=0, rather than using beta*K.
 diag=(ww4*(Qlist[0](x4)-T(pp)(x4))-eps*pp.integ()(x4))/S(x4)
 taps=[eps*card(y,j).integ()(x4)+ww4*T(card(y,j))(x4)-eps*diag*card(y,j)(x4)for j in range(4)]
 sc=[sum((w*pv(xx,j)for w,xx in zip(taps,y)),z)+diag*eps*pv(x4,j)for j in range(6)]
 hd=[sum((w*pv(xx,j)*vv for w,xx,vv in zip(taps,y,g)),z)+diag*ww4*pv(x4,j)for j in range(3)]
 for j in range(3):assert sc[j]==eps*x4**(j+1)/(j+1)+(ww4 if j==2 else z)
 read(x4,eps,ww4,sc,hd)
 def red(P,Q):return Y*P.integ()-(Y*P).integ(),T(Y*P)-Y*T(P)+U0(Y*Q)-Y*U0(Q)
 A1,B1=red(S+eps*pp,p(-eps));A2,B2=red(-(Y-x4)*pp,Y-x4)
 V=A1*B2-A2*B1
 assert not(V*(30*W4*W5)+hull(y+[x4])*Y**2*(Y-x4)**2*(P0**2)).c
 print(('exceptional W6=0'if exceptional else'ordinary W6 != 0')+': full physical scaled fourth reads and nine-degree homogeneous gate passed without division by its scalar mass.',flush=True)
gate(t0,a,d,False)
e=a*a+3*a+1;dd=5/(6*e);gate(t0,dd*(t0+a),dd,True)
