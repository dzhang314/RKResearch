"""Independent normalized taps and nonvertical-front checks. All arithmetic is modular integer arithmetic; no symbolic fourth/fifth row is used to form the trial determinants."""
from heads import *
from itertools import combinations
def inv(x,p):return pow(int(x)%p,-1,p)
def trial(fr,j,p,v,s0,y0):
 a,b=2+2*v,2-2*v if fr else 3+4*v; a%=p;b%=p;m=0 if fr else (1+6*v)*inv(2,p)%p;ha=(a-1)*inv(2,p)%p;hb=(b-1-m)*inv(2,p)%p
 a0,h0=(a,ha) if j==0 else (b,hb)
 def moms(z,h):return [(z-1-2*h)%p,(z*z*inv(2,p)-z-2*h)%p,(z**3*inv(3,p)-z*z-4*h*inv(3,p))%p]
 def h4(z):
  def row(k):m0,m1,m2=moms(z,k);return (m2-(a+b)*m1+a*b*m0)%p
  return -row(0)*inv(row(1)-row(0),p)%p
 hs=h4(s0);delta=hs*(s0-a0)%p;mf=moms(s0,hs);aa=(b*mf[0]-mf[1])*inv(b-a,p)%p;bb=(mf[0]-aa)%p
 at=a0**3-a0**4*inv(4,p)+2*h0+(m*a**3 if j else 0);ah=h0+(m*ha if j else 0);st=s0**3-s0**4*inv(4,p)+2*hs+aa*a**3+bb*b**3;sh=hs+aa*ha+bb*hb
 read=lambda A,H: (delta*A*inv(h0,p)+(H-hs*A*inv(h0,p))*(y0-a0))%p
 def both(h):
  mm=moms(y0,h);xs=(a,b,s0);ts=[]
  for i,X in enumerate(xs):
   u,w=[e for k,e in enumerate(xs) if i!=k];ts.append((mm[2]-(u+w)*mm[1]+u*w*mm[0])*inv((X-u)*(X-w),p)%p)
  tau=y0**3-y0**4*inv(4,p)+2*h+sum(X**3*b0 for X,b0 in zip(xs,ts));aH=h+sum(u*b0 for u,b0 in zip((ha,hb,hs),ts));return ((delta*tau-read(at,st)*h)%p,(delta*aH-read(ah,sh)*h)%p)
 t0,h0v=both(0);t1,h1=both(1);return (t0*h1-h0v*t1)*inv((s0-a0)**2*hs*(y0-a0)*(y0-s0),p)%p
def ev(m,p,v,s0,y0):
 return sum(int(c.p)*inv(int(c.q),p)*pow(v,t,p)*pow(s0,s,p)*pow(y0,y,p) for (y,s,g,r,t),c in m.to_dict().items())%p
def roots():
 from flint import fmpq_poly as Q
 g=Q([0,1]);L=1-20*g+90*g**2-140*g**3+70*g**4;t=1-2*g;x=1-g
 a=L(x)-g*L.derivative()(t);b=L(x)+g**3*L.derivative().derivative().derivative()(t)/3;J=4*g**3-12*g**2+3*g+2;H=-g**3+8*g*g+4*g-16
 assert a.resultant(b)==-187971840000 and J.resultant(H)==348784;return a,b,J,H
if __name__=='__main__':
 for p,vs in [(38833,(11785,27048)),(39503,(14094,25409))]:
  for v,fr,j in itertools.product(vs,(True,False),(0,1)):
   D,K,*_=directfield(fr,j);ct=0
   for s0,y0 in itertools.product(range(17,23),range(31,37)):
    try:k=trial(fr,j,p,v,s0,y0)
    except ValueError:continue
    assert k==ev(K,p,v,s0,y0);ct+=1
   assert ct>=25;print('literal three strict delivery taps at two fifth amplitudes; held-out grid',p,v,fr,j,ct)
 roots();print('two exact rear pole resultants reproduced')
