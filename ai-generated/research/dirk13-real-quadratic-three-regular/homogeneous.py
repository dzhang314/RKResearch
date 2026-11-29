from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk13-real-seventeen-fixed-quadratic-support'))
from quad import *
def gate(t,aa,dd,exceptional=False):
 J=2*t*aa-2*aa+1;AA=2*t*dd-2*aa+1;H=t*dd-aa+dd
 F=t*t*dd+6*t*aa*dd-t*aa-2*t*dd-6*aa**2-2*aa*dd+7*aa+dd-2
 P0=t*t*dd**2-2*t*aa*dd-6*t*dd**2+aa**2+6*aa*dd+dd**2-4*dd
 W3=3*P0+4*dd*AA;W4=4*P0+4*dd*AA;W5=5*P0+4*dd*AA
 y=[o,t];g=[o/2,o/2+aa*(t-1)]
 S,pp,K,D,E,U,C=dp(y,g);ee=K*dd**2+D*dd+E
 B=6*t*aa*dd+t*dd-6*aa**2-2*aa*dd+3*aa+dd
 assert len(ee.c)==2 and 6*J*ee[0]==-AA*B and 3*J*ee[1]==dd*F
 u=-ee[0]/ee[1];g3=pp(u)+dd*S(u)
 assert 4*dd*F**2*g3==-J*W3*AA**2
 y.append(u);g.append(g3)
 S,pp,K,D,E,U,C=dp(y,g);x=-AA*H/P0
 fourth=K*C[0]**2+D*C[0]*U[0]+E*U[0]**2
 assert not (fourth*(48*J*W3**2)-Y**2*(Y*P0+AA*H)**2*dd*F).c
 assert 12*J*P0*W3*C[0](x)==-dd*H*AA*F*W5
 if exceptional:
  assert not W5 and not U[0](x) and not C[0](x) and D(x)**2==4*K(x)*E(x)
  k=aa/dd-t;e=5*k**2+22*k+5
  B0=40*t*k+56*t+25*k**2-10*k-15;Q0=32*t**2+32*t*k-32*t+5*k**2-10*k+5
  assert F*e**2==-2*B0*(k-1)**2 and 2*e*g[1]==Q0
  assert 3*Q0*e**2*E(x)==-32*B0*(k-1)**2
  eps=-D(x)/(2*E(x))
 else:
  eps=U[0](x)/C[0](x)
 h=S(x)+eps*pp(x)
 Tlist,Qlist=dp(y,g,True)
 def T(P):return sum((q*b for q,b in zip(Tlist,P.c)),O)
 def U0(P):return sum((q*b for q,b in zip(Qlist,P.c)),O)
 diag=(h*(Qlist[0](x)-T(pp)(x))-eps*pp.integ()(x))/S(x)
 taps=[eps*card(y,j).integ()(x)+h*T(card(y,j))(x)-eps*diag*card(y,j)(x)for j in range(len(y))]
 sc=[sum((w*xx**j for w,xx in zip(taps,y)),z)+diag*eps*x**j for j in range(5)]
 hd=[sum((w*xx**j*G for w,xx,G in zip(taps,y,g)),z)+diag*h*x**j for j in range(3)]
 for j in range(4):assert sc[j]==eps*x**(j+1)/(j+1)+h*Tlist[j](x)
 for j in range(2):assert hd[j]==h*Qlist[j](x)
 def times(j):
  sc0=[];hd0=[]
  for i in range(3):
   yy=y[:i+1];gg=g[:i+1];z0=yy[-1];h0=gg[-1]
   tap=[card(yy,k).integ()(z0)+h0*T(card(yy,k))(z0)for k in range(i+1)]
   sc0.append((sum((w*xx**4 for w,xx in zip(tap,yy)),z)-z0**5/5)/h0)
   hd0.append(sum((w*xx**2*v for w,xx,v in zip(tap,yy,gg)),z)/h0)
  return sc0,hd0
 s4,q2=times(0)
 Tlist.append(inter(y+[x],s4+[(sc[4]-eps*x**5/5)/h]));Qlist.append(inter(y+[x],q2+[hd[2]/h]))
 def red(P,Q):return Y*P.integ()-(Y*P).integ(),T(Y*P)-Y*T(P)+U0(Y*Q)-Y*U0(Q)
 r1,b1=red(S+eps*pp,p(-eps));r2,b2=red(-(Y-x)*pp,Y-x)
 V=r1*b2-r2*b1
 assert not (V*(20*W3*W4)+P0**2*Y**2*hull(y+[x])*(Y-x)**2).c
 print('Q(t,a,d): physical homogeneous fourth and degree-eight fifth gates passed; W3/W4 determinant numerator checked without dividing by the fourth scalar mass.')
gate(t0,a,d)

k=a;dd=16/(5*k**2+22*k+5);gate(t0,dd*(t0+k),dd,True)
