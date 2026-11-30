"""Cardinal moments in the original noncubic fifth chart, with homogeneous rank losses retained."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-mixed-quintic-noncubic-star-fifth-pivots-weight-independent-eighth'))
from slices import *
from mass import Wfun,det
@lru_cache(None)
def massfull():
 fs,rs,(Kc,Qc),g,(S,T,Hq,F,ds,hF,N4,Pi)=prep();s=p;y=(3*s-1)/2;c=t-u;k=1+2*u-u*u;g=list(g)+[('C0',Kc),('C1',Qc)];E=X**2-4*X+2;H=(6-18*X+9*X**2-X**3)/8;S=div(S,s-y);T=div(T,s-y);D6=N4*(X-t)*(X-c);w=[Wfun(rd(D6*X**j)) for j in (2,1,0)]
 ea=[rd(H*z) for z in w]+[-co(T,2,i) for i in (0,1)];ea0=[(z%E) for z in ea];head0=[co(z,4,0) for z in ea0];head1=[co(z,4,1) for z in ea0];rrs=[div(rd(at(z,s)-at(z0,s)),at(E,s)) for z,z0 in zip(ea,ea0)]
 rry=[div(rd((hF*at(z,y) if j<3 else -F*at(co(T,2,j-3),y))-F*at(z0,y)),at(E,y)) for j,(z,z0) in enumerate(zip(w+[None,None],ea0))];ry=[div(rd(a-F*b),y-s) for a,b in zip(rry,rrs)]
 rows=[head0,head1,rrs,ry];mm=[rd((-1)**j*det([r[:j]+r[j+1:] for r in rows])) for j in range(5)];print('raw noncubic mass vector degree pattern',[z.degrees() for z in mm],flush=True)
 for nm,guard in g:
  cnt=0
  while all(z and qr(z,guard)[1]==0 for z in mm):mm=[qr(z,guard)[0] for z in mm];cnt+=1
  if cnt:print('true noncubic global projective mass removal',nm,cnt,flush=True)
 m0,m1,m2,mu,tau=mm;shape=lambda f:rd(mu*co(f,2,0)+tau*co(f,2,1));ss,tt,p6=map(shape,(S,T,Pi));sc,st=at(ss,c),at(ss,t);tc,t0=at(tt,c),at(tt,t);wc=rd(sum((a*v for a,v in zip(mm,w)),zero));L=[rd(2*sc*t0-k*st*tc),rd(sc*at(wc,c)-tc*tc),rd(st*at(wc,t)-t0*t0)]
 # Complement and true sixth are quadratic even at rank loss.
 a,b,cc=mm[:3];d,e,f=[co(p6,4,j) for j in (2,1,0)];L.append(rd(rd(a*f-cc*d)**2-rd(a*e-b*d)*rd(b*f-cc*e)))
 rs0=[]
 for z in L:
  x,ee=pay(z,g);rs0.append(x);print('source noncubic true signed parents',z.degrees(),ee,x.degrees(),len(x.to_dict()),flush=True)
 return rs0,mm,g
if __name__=='__main__':massfull()
