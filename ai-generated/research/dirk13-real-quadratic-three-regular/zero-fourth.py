from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk13-real-seventeen-fixed-quadratic-support'))
from quad import *
def site(t,aa,dd,exceptional=False):
 y=[o,t];g=[o/2,o/2+aa*(t-1)]
 S,pp,K,D,E,U,C=dp(y,g);ee=K*dd**2+D*dd+E;u=-ee[0]/ee[1]
 g3=pp(u)+dd*S(u);y.append(u);g.append(g3);S,pp,K,D,E,U,C=dp(y,g)
 J=1+2*aa*(t-1);A=2*t*dd-2*aa+1;H=t*dd-aa+dd
 F=t*t*dd+6*t*aa*dd-t*aa-2*t*dd-6*aa**2-2*aa*dd+7*aa+dd-2
 B=6*t*aa*dd+t*dd-6*aa**2-2*aa*dd+3*aa+dd
 P=t*t*dd**2-2*t*aa*dd-6*t*dd**2+aa**2+6*aa*dd+dd**2-4*dd;W3=3*P+4*dd*A
 assert 12*J*W3*U[0](z)==t*H*A*B
 assert not (pp(z)*U[0](z)+S(z)*C[0](z))
 if exceptional:
  b=-pp(z)/S(z)
  assert not U[0](z) and not C[0](z)
  assert D(z)**2==4*K(z)*E(z) and 2*K(z)*b+D(z)==0
  assert 3*(2*t*dd+2*dd-1)*(2*t**2*dd-2*dd+1)*K(z)==-8*dd*(2*dd-1)*t**2*(t+1)**2
  assert (2*t*dd+2*dd-1)*u==-(2*dd-1)*(t+1)
site(t0,a,d);site(t0,d*(t0+1),d,True)
print('Fresh clock zero forces head zero, including the H=0 double-root fiber.')
