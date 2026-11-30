"""One occupied endpoint among four distinct early clocks; complete original-coordinate elimination."""
from pathlib import Path
import sys,itertools
r=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(r/'sdirk-eight-six-ordinary-silent-eighth-both-tail-pegs'))
from overlap import *
def subq(q,U,s,y):
 S=zY
 for (iv,iu,ig,ir,is0,iy),co in q.to_dict().items():
  assert ir==0;S=rd(S+co*tt**iv*uu**iu*U**(4-ig)*s**is0*y**iy)
 return S
def msm(pe,U,n):
 co=[iY]
 for e in pe:co=[rd(-e*co[0])]+[rd(co[i-1]-e*co[i]) for i in range(1,len(co))]+[co[-1]]
 return [rd(sum(a*U**i/(1+j+i) for i,a in enumerate(co))) for j in range(n)]
def rdz(P,p,v,u):
 h=nmod_mpoly_ctx.get(('r','z'),p);d={}
 for (i,j,k,l,s,y),a in P.to_dict().items():
  assert k==s==0;ky=(l,y);d[ky]=(d.get(ky,0)+int(a.p)*pow(int(a.q),-1,p)*pow(v,i,p)*pow(u,j,p))%p
 return h.from_dict(d)
def ev(P,M,r,z):
 w=M.zero()
 for (i,j),v in P.to_dict().items():w+=int(v)*r**i*z**j
 return w
@lru_cache(None)
def src(fr,i,e):
 ch,o=geometry(fr);A,B=o[0],o[1];t=(A,B)[i]+e*uu if i<2 else rr;U=1+t;s=rr if i<2 else (t-e*uu if i==2 else yy);y=yy if i!=3 else t-e*uu;pe=[A,B,s,y,t-(1-e)*uu];q=subq(ch[4],U,s,y);M=msm(pe,U,3);h=rd(M[0]*M[2]-M[1]**2)
 assert q.degrees()[5]==h.degrees()[5]==2;P=rd(q.resultant(h,5));n=(8 if i<2 else (28 if fr=='star' else 30));assert P.degrees()[3]==n and gcds(o[7],o[8])==1
 assert rd(ch[4]*o[6])==rd(ch[2]*ch[1]-ch[3]*ch[0]);print('entire original ordinal and masked resultant',fr,i+2,'ninth' if e else 'last','ordinal degrees',(q.degrees()[3],q.degrees()[5]),'mask degrees',(h.degrees()[3],h.degrees()[5]),'full projection',n,flush=True)
 return P,q,h,t,pe,ch,o
def physical(fr,i,e,p,v,u,S,Z,g,pp):
 Y=Z.gen();A,B,s,y=pp[:4];ch,o=src(fr,i,e)[-2:];get=lambda q:val(mod(q,p,v,u),Z,g,s,y)[0];ea,et,pa,pt=map(get,ch[:4]);d=get(o[6]);E3=(y-A)*(y-B)*(y-s);assert not d.is_zero() and not(ea.is_zero() and et.is_zero());ea0=ea if not ea.is_zero() else et
 h5=H4(y,A,B)-E3*(pa/ea if not ea.is_zero() else pt/et);off=h5-H4(y,A,B);assert (ea*off+E3*pa).is_zero() and (et*off+E3*pt).is_zero();m=S(0) if fr=='star' else S(1+6*v)/2;hs=[(A-1)/2,(B-1-m)/2,H4(s,A,B),h5];N=Z.one()
 for ee in pp:N*=Y-g*ee
 m0,m1,m2=[I(N*Y**j) for j in range(3)];assert m0*m2==m1*m1 and not m0.is_zero();D=N*(m0*Y-m1);cs=[hs[k]*I(D//(Y-g*pp[k])) for k in range(4) if k!=i];out=d*ea0*m0
 for a,b in itertools.combinations(cs,2):out*=a-b
 assert not out.is_zero();return out
def run(fr,i,e,p,v,u,hh=None,fib=None,site=None):
 assert (2*v*v-1)%p==0 and (4*v)%p and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p
 P,q,h,t,pe,ch,o=src(fr,i,e);H=modrr(P,p,v,u);de=P.degrees()[3];assert H.degree()==de and H.gcd(H.derivative())==1;H=H/H.leading_coefficient()
 if hh is not None:assert hh/hh.leading_coefficient()==H
 cd=[rdz(m,p,v,u) for m in [q,h,t]+pe];K=fq_default_ctx(p,1);V=fq_default_poly_ctx(K);rec=[];cnt=0
 for ft,ex in factors(H):
  assert ex==1;F,W,ip,th=extend(K,V,V(list(map(int,ft.coeffs()))));X=W.gen();aa,bb=[ev(z,W,th,X) for z in cd[:2]]
  if fib is not None:qu,hm=fib(fr,i,e,p,v,u,F,W,th);assert qu==aa and hm==bb
  piv=aa[2] if aa.degree()==2 else bb[2];assert not piv.is_zero();GG=aa.gcd(bb);assert GG.degree()==1;wt=int(piv.norm())%p
  for fz,me in factors(GG):
   assert me==1;S,Z,jp,z=extend(F,W,fz);r0=jp(th);t0,*pp=[ev(k,Z,r0,z)[0] for k in cd[2:]];G=1+t0
   for a,b in itertools.combinations(pp,2):G*=a-b
   assert not G.is_zero() and pp[i]==t0-e*u and pp[-1]==t0-(1-e)*u;gg=1/(1+t0);h=G*(site or physical)(fr,i,e,p,v,u,S,Z,gg,pp);assert not h.is_zero();wt=wt*int(h.norm())%p;cnt+=ft.degree()*fz.degree()
  assert wt;rec.append((ft,wt))
 assert cnt==de;print('complete one matched terminal',fr,i+2,'ninth' if e else 'last',p,v,u,'true parent and full joint fifth fields',de,cnt,flush=True);return H,rec
