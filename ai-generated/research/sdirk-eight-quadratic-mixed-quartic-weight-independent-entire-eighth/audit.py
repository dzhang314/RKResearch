"""Rebuild the true nonhole-head planes without ever saturating by the resultant of S and T."""
from pathlib import Path
import sys,subprocess
from flint import fmpq_poly
root=Path(__file__).resolve().parent.parent
def pick(path):sys.path.insert(0,str(root/path))
def regstar():
 pick('sdirk-eight-coprime-mixed-quartic-star-gap-weight-independent-eighth')
 import star as m
 rv,ev,op,scalar,y,s,t=m.rv,m.ev,m.op,m.scalar,m.y,m.s,m.g; A,B,H,C,L,Y,E,D,e,z,tc,tl,fc,fl,S,T,bs=m.head();K=rv(E*(y-s)*(y-Y));V=rv(E*(y-s));P=m.div(rv(C*tl-L*tc),V);lam=rv(op(T,0,2)*op(tl,0,2));R=rv(z*lam*K-fl*D*e*ev(P,0,Y)*V-z*T*tl);assert R.degrees()[0]<=3
 W,_=m.middle();divs=rv(bs[0]*H*ev(E,0,s)**2)
 assert scalar(rv(K*W*divs))==scalar(rv(z*T*T*L+S*R)) and m.div(fl,bs[0])
 f=ev(W,0,t);j=m.div(rv(ev(W,0,t-y)-f),y);k=1+2*y-y*y;h=rv(2*ev(S,0,t-y)*ev(T,0,t)-k*ev(S,0,t)*ev(T,0,t-y));phi=y**3-4*y*y-y+2;norm=lambda a:rv(phi.resultant(rv(a%phi),0))
 a=norm(h);h=m.div(a,rv(H**3*ev(E,0,s)**3));gen=[scalar(f),scalar(norm(j)),scalar(h)];ref=m.planes()[0];assert gen==ref
 print('first-law cleared four-head cubic and all three no-global-guard planes exactly match', [f.degrees()[1:3] for f in gen],flush=True)
def altstar():
 pick('sdirk-eight-coprime-mixed-quartic-alternate-star-weight-independent-eighth')
 import alt as m
 rv,ev,op,scalar,y,q,t=m.rv,m.ev,m.op,m.scalar,m.y,m.s,m.g;A,B,H,C,L,Y,E,D,*_=m.head();H=ev(H,1,y);S,T,M,W,F,(n,d,N,dl,a,b,t2)=m.regular();t0,t1=op(T,0,0),op(T,0,1);K=m.node(n);L0=rv(((B-y)*ev(L,0,A)*m.inv(ev(H,0,A))+(y-A)*ev(L,0,B)*m.inv(ev(H,0,B)))*m.inv(B-A))
 pair=rv(n*y*y-d*y+n*q);hr=rv(pair.resultant(H,0));pr0=rv(n*(6*n+q*(d-9*n)));pr1=rv((q-18)*n*n+9*d*n-d*d);a0=rv(n*(t0-q*t2));a1=rv(n*t1+d*t2)
 kh=rv(8*n*(a0*(n*pr0+pr1*d)+n*a1*pr1*q)+8*n*n*(a1*pr0-a0*pr1)*y)
 m.div(rv(H*kh-N*T),pair)
 rat=m.div(N,hr);rn=m.div(rat,n*n);assert rn.degrees()==(0,0,0,0,0) and rn
 co=rv(-N*L0*T-dl*E*kh);assert co.degrees()[0]<=3
 assert scalar(rv(n*n*dl*K*W))==scalar(rv(N*T*T*L+S*co))
 f=ev(W,0,t);j=m.div(rv(ev(W,0,t-y)-f),y);k=1+2*y-y*y;h=rv(2*ev(S,0,t-y)*ev(T,0,t)-k*ev(S,0,t)*ev(T,0,t-y));phi=y**3-4*y*y-y+2;norm=lambda a:rv(phi.resultant(rv(a%phi),0))
 gen=[scalar(f),scalar(norm(j)),scalar(norm(h))];assert gen==m.planes()
 print('strict alternate genuine cubic N/res(H)/n^2, its full n^2 D_L scale and the three unsaturated planes',str(rn),[f.degrees()[1:3] for f in gen],flush=True)
def seam():
 pick('sdirk-eight-coprime-mixed-quartic-arithmetic-cross-weight-independent-eighth')
 import cross, cross_field as cf
 for ix in (0,1):
  n=cross.clock0()[ix][0];K=cf.NF(cross.Qq(n));(F,G,J),r,hist=cross.solve(ix)
  def coeff(z):
   d=z.to_dict();assert all(not(i or v or w) for i,j,k,v,w in d)
   return K.tr([cross.Qq([d.get((0,j,k,0,0),0) for j in range(n.degree())]) for k in range(z.degrees()[2]+1)])
  f,g,h=map(coeff,(F,G,J));r0=cf.common(K,cf.common(K,f,g,"raw terminal/coquartic"),h,"raw joint")
  assert len(r0)==1 and len(r)==1 and hist==[]
  print('arithmetic J=0 original terminal unit before any shape/clock guards',n.degree(),[len(z)-1 for z in (f,g,h)],flush=True)
def arithmetic():
 pick('sdirk-eight-coprime-mixed-quartic-arithmetic-regular-weight-independent-eighth')
 import actual as m
 x,y,s,t=m.X,m.Y,m.s0,m.t0;rd=m.red;at=lambda p,i:m.sub(p,0,i)
 Q,fc,fl,hn,hs,J,D,A,B,C,L,tc,tl=m.geometry0();Q1,S,T,W,d,c,g,fl0,fc0,*_=m.actual();assert Q==Q1
 E=rd((x-A)*(x-B)*(x-s));bb=rd(E*(x-y));e2=rd((s-A)*(s-B))
 assert m.red(e2*fc0-fc)==m.zz and m.red(e2*fl0-fl)==m.zz
 tc=m.ex0(tc,e2);tl=m.ex0(tl,e2);psi=rd(hn*tl+fl0*E);r=rd(T*psi);b=r.degrees()[0];assert b==5
 aa=m.coef(r,0,5);q=rd(aa*x+m.coef(r,0,4)-aa*m.coef(bb,0,3));rem=rd(r-bb*q);assert rem.degrees()[0]<=3
 assert not rd(bb*W-(hs*hn*T*T*L-S*rem))
 print('arithmetic J nonzero, genuine regular shape: original undivided cubic cofactor identity; denominator list is h4 and true stage gaps only',W.degrees()[:4],flush=True)
def source():
 x=fmpq_poly([0,1]);phi=x**3-4*x*x-x+2;k=1+2*x-x*x
 assert (2-x)*phi+(4*x-x*x)*k==4 and phi(0)==2
 print('ordinary terminal and penultimate reverse units: (2-u)phi+(4u-u^2)k = 4, phi(0)=2',flush=True)
acts=dict(first=regstar,alternate=altstar,seam=seam,arithmetic=arithmetic,source=source)
if __name__=='__main__':
 if len(sys.argv)>1:acts[sys.argv.pop()]()
 else:
  for name in acts:subprocess.run([sys.executable,'-Bu',str(Path(__file__).resolve()),name],check=True)
