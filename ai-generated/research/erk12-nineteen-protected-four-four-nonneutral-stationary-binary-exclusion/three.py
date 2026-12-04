from ring import *

def run(e0,a0,mu,tmod):
 X=configure(tmod);t=E(T);a=E(a0);e=E(e0);sig=2*t;s0=a/t
 rawp=P(monic(mu));p=rawp/rawp(t);Pa=p(a);R=p(sig)
 H=p(t*X)-X**2*(2-X);Q=H.idiv(X-s0).mon()
 D3=(X-sig)*(Q(X/t)).mon()
 psi2=-(4+R)/(3*R)
 q2=Q(E(2));q2d=Dj(Q)(E(2));b1=(-3*psi2-2-q2d/q2)/q2
 Ua=-Pa*Q(s0)*(1/q2+(s0-2)*b1)/(3*(2-s0))
 Us=4*psi2
 assert Ua and Us
 NN=[];Phiq=[];F=[];H0=[]
 def hr(ff):return interp([(E(r),ff(E(r))/D3(E(r))) for r in mu])
 for i in range(4):
  N=D3*X**i if i<3 else P()
  beta=-N(a)/Ua
  qs=beta*Us/(R+4);q0=N(E(0))/p(E(0))
  q=q0*(1-X/sig)+qs*X/sig+(X*(X-sig) if i==3 else P())
  ph=N-p*q;f=Ji(ph)
  NN.append(N);Phiq.append(ph);F.append(f);H0.append(hr(f))
 D=X**2*(X-sig)**2;F0=Ji(D);F2=Ji(F0);h0=hr(F0);h2=hr(F2)
 guard=D3*(X-a)*p
 # raw eighth
 w=F0(a)/(D3(a)*h0(a))
 Hraw=[h+p*((f(a)/(w*D3(a))-h(a))/Pa) for f,h in zip(F,H0)]
 Hraw2=h2+p*((F2(a)/(w*D3(a))-h2(a))/Pa)
 z8=[ph(a)-w*n(a) for ph,n in zip(Phiq,NN)]
 r8=Hraw2
 for d in det2(Hraw,z8):r8=r8.gcd(d)
 r8=guardcut(r8,guard)
 # canonical eighth and raw ninth
 d0=(p*h2(a)-Pa*h2).idiv(X-a)
 dn=[(p*h(a)-Pa*h).idiv(X-a) for h in H0]
 raw9rows=[f(a)*d0-F2(a)*v for f,v in zip(F,dn)]
 n8=[P(1),X,X**2,P()]
 r9=None
 for d in det2(raw9rows,n8):r9=d if r9 is None else r9.gcd(d)
 r9=guardcut(r9,guard)
 # two canonical rows
 bk=[biform(p,h) for h in H0]
 qs=[biform(p,h2),bk[3],[f-X*g for f,g in zip(bk[1],bk[0])],[f-X**2*g for f,g in zip(bk[2],bk[0])]]
 rcc=None
 for f,g in combinations(qs,2):
  d=res(f,g)
  rcc=d if rcc is None else rcc.gcd(d)
  rcc=guardcut(rcc,guard)
  if rcc.d()==0:break
 return r8.d(),r9.d(),rcc.d()
