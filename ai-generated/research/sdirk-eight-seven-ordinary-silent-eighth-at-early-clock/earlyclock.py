import sys,itertools
from pathlib import Path
r=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(r/'sdirk-eight-six-ordinary-silent-eighth-one-tail-peg'))
from single import *
from fifth_graph import invc
def sup(q,U,s,y,grade):
 C=zY
 for (iv,iu,ig,ir,is0,iy),co in q.to_dict().items():
  assert ir==0 and ig<=grade;C=rd(C+co*tt**iv*uu**iu*U**(grade-ig)*s**is0*y**iy)
 return C
@lru_cache(None)
def src7(fr,loc):
 ch,o=geometry(fr);ea,et,pa,pt,q=ch[:5];A,B,m,ha,hb,H=o[:6];t=rr;U=1+t;s=t-2*uu if loc==4 else yy;y=yy if loc==4 else t-2*uu;qd=sup(q,U,s,y,4);j=(y-A)*(y-B)*(y-s);hy=Az(H,4,y);aa=rd(-sup(ea,U,s,y,4)*hy+j*sup(pa,U,s,y,4));bb=rd(-sup(et,U,s,y,4)*hy+j*sup(pt,U,s,y,4))
 if loc==4:
  P=Az(H,4,s);G=[qd]
 else:
  P,P2=[rd(qd.resultant(f,5)) for f in (aa,bb)];assert (P.degrees()[3],P2.degrees()[3])==(32,32 if fr=='star' else 33);G=[qd,aa,bb,rd(j*sup(ch[6],U,s,y,0)-sup(ch[5],U,s,y,0)*hy)]
 assert rd(ch[4]*o[6])==rd(ch[2]*ch[1]-ch[3]*ch[0]) and gcds(o[7],o[8])==1
 if loc==5:assert rd(sup(o[8],U,s,y,0)*aa-sup(o[7],U,s,y,0)*bb)==rd(sup(o[6],U,s,y,4)*G[-1])
 print('entire original clock parents and ordinal projection grades',fr,loc,P.degrees()[3],None if loc==4 else P2.degrees()[3],[q.degrees()[5] for q in G],flush=True)
 return P,None if loc==4 else P2,G,[A,B,s,y,t-uu,t],ch,o
def obs(fr,loc,p,v,u,S,Z,g,ps):
 Y=Z.gen();A,B,s,y=ps[:4];ch,o=src7(fr,loc)[-2:];get=lambda z:val(mod(z,p,v,u),Z,g,s,y)[0];ea,et,pa,pt=map(get,ch[:4]);d=get(o[6]);assert not d.is_zero();E3=(y-A)*(y-B)*(y-s);h4=H4(s,A,B);piv=S(1)
 if loc==4:
  assert h4.is_zero() and not(ea.is_zero() and et.is_zero());piv=ea if not ea.is_zero() else et;h5=H4(y,A,B)-E3*(pa/ea if not ea.is_zero() else pt/et)
 else:h5=S(0)
 of=h5-H4(y,A,B);assert (ea*of+E3*pa).is_zero() and (et*of+E3*pt).is_zero();m=S(0) if fr=='star' else S(1+6*v)/2;hs=[(A-1)/2,(B-1-m)/2,h4,h5];N=Z.one()
 for e in ps:N*=Y-g*e
 m0,m1=I(N),I(Y*N);assert not m0.is_zero();D=N*(m0*Y-m1);jr=loc-2;r=g*ps[jr];cs=[(hs[j]*I(D//(Y-g*ps[j])),g*ps[j]-r) for j in range(4) if j!=jr];out=d*piv*m0
 for (a,b),(c,k) in itertools.combinations(cs,2):out*=a*k-c*b
 assert not out.is_zero();return out
def run(fr,loc,p,v,u,raw=None,fib=None,site=None):
 assert (2*v*v-1)%p==0 and (4*v)%p and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p
 P,P2,G,pp,ch,o=src7(fr,loc);R=modrr(P,p,v,u);R2=None if P2 is None else modrr(P2,p,v,u);assert R.degree()==P.degrees()[3] and (R2 is None or R2.degree()==P2.degrees()[3]);H=R/R.leading_coefficient() if R2 is None else R.gcd(R2)
 if raw is not None:assert raw==(R,R2)
 base=H//H.gcd(H.derivative());base=base/base.leading_coefficient();assert base.gcd(base.derivative())==1 and H%base==0 and base**3%H==0;assert (H.degree(),base.degree())==((3,3) if loc==4 else (21,17 if fr=='star' else 21))
 cs=[rdz(q,p,v,u) for q in G+pp];K=fq_default_ctx(p,1);V=fq_default_poly_ctx(K);rr=[];nn=0;empty=0
 for ft,ex in factors(base):
  assert ex==1;F,W,ip,th=extend(K,V,V(list(map(int,ft.coeffs()))));X=W.gen();es=[ev(a,W,th,X) for a in cs[:len(G)]]
  if fib is not None:
   ew=fib(fr,loc,p,v,u,F,W,th)
   # At a purely projected false fourth with zero physical direct pivot one may interpolate on the generic s line as usual.
   assert ew==es
  piv=next((f.leading_coefficient() for f,q in zip(es,G) if f.degree()==q.degrees()[5]),None);assert piv is not None;gcd=es[0]
  for e in es[1:]:gcd=gcd.gcd(e)
  w=int(piv.norm())%p;empty+=ft.degree()*(gcd.degree()==0)
  for fz,em in factors(gcd):
   assert em==1;S,Z,jp,z=extend(F,W,fz);T=jp(th);ps=[ev(a,Z,T,z)[0] for a in cs[len(G):]];unit=1+T
   for c,k in itertools.combinations(ps,2):unit*=c-k
   assert not unit.is_zero() and ps[loc-2]==T-2*u;gg=1/(1+T);wt=unit*(site or obs)(fr,loc,p,v,u,S,Z,gg,ps);assert not wt.is_zero();w=w*int(wt.norm())%p;nn+=ft.degree()*fz.degree()
  assert w;rr.append((ft,w))
 print('actual early absent-clock copy',fr,loc,p,v,u,'complete base before/after multiplicity',H.degree(),base.degree(),'actual-compatible joint ordinal fields / no finite fourth',nn,empty,flush=True);return base,rr,None if R2 is None else (R//H,R2//H)
