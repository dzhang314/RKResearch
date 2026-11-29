from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk13-real-seventeen-fixed-quadratic-support'))
from quad import *
def test(t,aa,dd,tag):
 y=[o,t];g=[o/2,o/2+aa*(t-1)];S,pp,K,D,E,U,C=dp(y,g);ee=K*dd**2+D*dd+E;u=-ee[0]/ee[1];g3=pp(u)+dd*S(u);y.append(u);g.append(g3)
 S,pp,K,D,E,U,C=dp(y,g);x=5*(1-a)/4 if tag=='W' else z
 assert not U[0](x)
 return u,K(x)
t=t0;k=a;dd=16/(5*k**2+22*k+5)
u1,K1=test(t,dd*(t+k),dd,'W')
u0,K0=test(t,d*(t+1),d,'H')

B0=40*t*k+56*t+25*k**2-10*k-15;C0=20*t*k+12*t+15*k**2-10*k-5
Q0=32*t**2+32*t*k-32*t+5*k**2-10*k+5
M=800*t**2*k**2+2240*t**2*k+32*t**2+1200*t*k**3+1520*t*k**2-2800*t*k+80*t+375*k**4-300*k**3-550*k**2+500*k-25
assert 4*B0*u1==-5*(k-1)*C0 and 1536*B0*Q0*K1==-M**2
assert 3*(2*t*d+2*d-1)*(2*t**2*d-2*d+1)*K0==-8*d*(2*d-1)*t**2*(t+1)**2
yy=[o,t];gg=[o/2,o/2+a*(t-1)];S,q,K,D,E,U,C=dp(yy,gg);ee=K*d**2+D*d+E;vv=-ee[0]/ee[1];gg.append(q(vv)+d*S(vv));yy.append(vv)
S,q,K,D,E,U,C=dp(yy,gg);A=2*t*d-2*a+1; H=t*d-a+d;B=6*t*a*d+t*d-6*a**2-2*a*d+3*a+d
P=t**2*d**2-2*t*a*d-6*t*d**2+a**2+6*a*d+d**2-4*d;W3=3*P+4*d*A;J=1+2*a*(t-1)
assert 12*J*W3*U[0](z)==t*H*A*B
print('Q(t,a,d), Q(t,k), Q(t,d): zero fourth vertical and exceptional W5 fourth vertical cross-multiplied exactly.')
