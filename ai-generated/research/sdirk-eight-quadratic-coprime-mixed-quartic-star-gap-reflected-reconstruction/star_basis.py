"""The actual star-gap shape, with rank loss and vanishing fourth not presupposed away.
The only import outside this packet is committed prior code for the two paid fifth taps."""
from pathlib import Path
import os,sys,itertools,time,pickle,gzip,tempfile
from math import gcd,lcm
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-pure-cubic-one-shared-all-placements'))
from source import *
from flint import fmpz_poly as Z,fmpq_poly as U,nmod_poly as M,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
def cache(f):
 p=Path(os.environ.get('RK8_WORK',str(Path(tempfile.gettempdir())/'strict8-regular-proof-cache')));p.mkdir(parents=True,exist_ok=True);return p/f
rv=red;opv=op;evv=ev
def div(a,b):
 q,r=divmod(a,b);q=rv(q);assert not rv(r) and rv(q*b)==a;return q
def scalar(p):
 if not p:return p
 return p/next(iter(p.terms()))[1]
def un(p):
 assert not any(i or k or v or w for i,j,k,v,w in p.to_dict())
 return U([p.to_dict().get((0,j,0,0,0),0) for j in range(1+p.degrees()[1])])
@lru_cache(None)
def inputs():
 (Ea,Et,Pa,Pt,_,_,_),(A,B,m,ha,hb,H,D0,*_)=geometry('star')
 Ea,Et,Pa,Pt,A,B,H,D0=map(src,(Ea,Et,Pa,Pt,A,B,H,D0));h=g+1
 homog=lambda f:rv(sum((op(f,2,j)*h**(4-j) for j in range(5)),O))
 Ea,Et,Pa,Pt,D0=map(homog,(Ea,Et,Pa,Pt,D0));Y=(3*s-1)/2;E=rv((y-A)*(y-B));V=rv(E*(y-s));H_y=ev(H,1,y);C=rv(y**3-3*h*y*y/2+3*h*h*y/5-h**3/20);L=rv(y**4-2*h*y**3+9*h*h*y*y/7-2*h**3*y/7+h**4/70)
 e,z,et,zt=[ev(f,0,Y) for f in (Ea,rv(V*Pa-Ea*H_y),Et,rv(V*Pt-Et*H_y))];assert not rv(e*zt-et*z)
 return A,B,H,C,L,Y,E,V,D0,e,z,et,zt
@lru_cache(None)
def head():
 A,B,H,C,L,Y,E,V,D0,e,z,et,zt=inputs();ha=ev(H,1,A);hb=ev(H,1,B);D=rv(H*ev(E,0,s));ts=[];fs=[];q=rv((s-1)*ev(E,0,s)*ev(E,0,Y))
 for Q in (C,L):
  R0=rv(((B-y)*ev(Q,0,A)*inv(ha)+(y-A)*ev(Q,0,B)*inv(hb))*inv(B-A));T=rv(D*R0+(ev(Q,0,s)-H*ev(R0,0,s))*E);ts.append(T);fs.append(div(rv(D*e*ev(Q,0,Y)+z*ev(T,0,Y)),q))
 TC,TL=ts;FC,FL=fs;bs=[h for h,k in FL.factor()[1]];assert len(bs)==2 and scalar(op(TL,0,2))==scalar(ev(E,0,s)*bs[0]);S=rv(FL*C-FC*L);T=rv(FL*TC-FC*TL)
 print('regular early slopes and fitted shape',[(q.degrees()[1:3]) for q in (e,z,FC,FL,*bs)],S.degrees()[:3],T.degrees()[:3],flush=True)
 return A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs
@lru_cache(None)
def middle():
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();V=rv(E*(y-s));P=div(rv(C*TL-L*TC),V);l0=rv(op(T,0,2)*op(TL,0,2));raw=div(rv(z*l0*S*(y-Y)-FL*D*e*ev(P,0,Y)*S-z*FL*T*P),y-Y)
 W=scalar(div(raw,rv(bs[0]*H*ev(E,0,s)**2)));N=scalar(ev(W,0,g));assert W.degrees()[:3]==(4,19,24);return W,N
@lru_cache(None)
def early(i):
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();W,N=middle();zz=[A,B,s,Y][i-2];u=y;t=g;c=t-u;k=1+2*u-u*u;Wt=ev(W,0,t);St=ev(S,0,t);Tt=ev(T,0,t)
 w0=div(rv((y-zz)*W*St-(t-zz)*Wt*S),y-t);wz=scalar(div(w0,H if i==4 else z if i==5 else I));ff=div(rv(ev(W,0,c)*Tt-k*Wt*ev(T,0,c)),u);f=scalar(div(ff,rv(H*ev(E,0,s))));return zz,wz,f
@lru_cache(None)
def mirror(i):
 zz,W,f=early(i);K=rv(ev(W,0,g-1+y));fk=rv(ev(f,0,1+y));p0,p1,p2,p3=[op(fk,0,j) for j in range(4)];e,d,c,b,a=[op(K,0,j) for j in range(5)];return [rv(p3*p0-p2*p1),rv(p3*d-p1*b),rv(p2*d-p0*b),rv(a*p1*p1-c*p1*p3+e*p3*p3),rv(a*p0*p0-c*p0*p2+e*p2*p2)]
if __name__=='__main__':
 m=mirror(4);print('complete reflected parity source degrees', [q.degrees()[1:3] for q in m])
