import sys,itertools
from pathlib import Path
r=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(r/'sdirk-eight-six-ordinary-silent-eighth-one-tail-peg'))
from single import *
from fifth_graph import invc
@lru_cache(None)
def source(fr,i,e):
 ch,o=geometry(fr);A,B,m,ha,hb,H=o[:6];t=(A,B)[i]+e*uu if i<2 else rr;U=1+t;s=rr if i<2 else (t-e*uu if i==2 else yy);y=yy if i!=3 else t-e*uu;r=t-2*uu;pe=[A,B,s,y,t-(1-e)*uu,r];q=subq(ch[4],U,s,y);ms=msm(pe,U,2);hs=[ha,hb,Az(H,4,s)];idx=[k for k in range(3) if k!=i][:2];a,b=idx;ns=[msm([p for j,p in enumerate(pe) if j!=k],U,2) for k in idx];ws=[rd(ms[0]*m[1]-ms[1]*m[0]) for m in ns];H=rd(hs[a]*(pe[b]-r)*ws[0]-hs[b]*(pe[a]-r)*ws[1]);P=rd(q.resultant(H,5));pad=rr-(B if i==0 else A) if i<2 else U;de=P.degrees()[3];P=qmon(qmon(P,pad,3),pad,3);deg=P.degrees()[3];assert deg==(8 if i<2 else (30 if fr=='star' else 32)) and de==deg+2 and q.degrees()[5]==H.degrees()[5]==2;assert rd(ch[4]*o[6])==rd(ch[2]*ch[1]-ch[3]*ch[0]) and gcds(o[7],o[8])==1
 print('literal one-end late eighth copy: full and genuine paid resultant degrees',fr,i+2,'ninth' if e else 'last',de,deg,flush=True);return P,q,H,t,pe,ch,o
def physical(fr,i,e,p,v,u,S,Z,g,pp):
 Y=Z.gen();A,B,s,y=pp[:4];ch,o=source(fr,i,e)[-2:];get=lambda q:val(mod(q,p,v,u),Z,g,s,y)[0];ea,et,pa,pt=map(get,ch[:4]);d=get(o[6]);E3=(y-A)*(y-B)*(y-s);assert not d.is_zero() and not(ea.is_zero() and et.is_zero());ea0=ea if not ea.is_zero() else et
 h5=H4(y,A,B)-E3*(pa/ea if not ea.is_zero() else pt/et);off=h5-H4(y,A,B);assert (ea*off+E3*pa).is_zero() and (et*off+E3*pt).is_zero();m=S(0) if fr=='star' else S(1+6*v)/2;hs=[(A-1)/2,(B-1-m)/2,H4(s,A,B),h5];N=Z.one()
 for ee in pp:N*=Y-g*ee
 # A single missing site w leaves the same unknown homogeneous coordinate (1,-w) in all four rows.
 m0,m1=I(N),I(Y*N);ij=[k for k in range(4) if k!=i];rows=[[m1,m0]]
 for a,b in itertools.combinations(ij,2):
  J=hs[a]*(pp[b]-pp[-1])*(N//(Y-g*pp[a]))-hs[b]*(pp[a]-pp[-1])*(N//(Y-g*pp[b]));rows.append([I(Y*J),I(J)])
 out=next((a*k-b*c for (a,b),(c,k) in itertools.combinations(rows,2) if a*k!=b*c),None);assert out is not None;return d*ea0*out
def run(fr,i,e,p,v,u,hh=None,fib=None,site=None):
 assert (2*v*v-1)%p==0 and (4*v)%p and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p
 P,q,h,t,pe,ch,o=source(fr,i,e);H=modrr(P,p,v,u);de=P.degrees()[3];assert H.degree()==de and H.gcd(H.derivative())==1;H=H/H.leading_coefficient()
 if hh is not None:assert hh/hh.leading_coefficient()==H
 cd=[rdz(m,p,v,u) for m in [q,h,t]+pe];K=fq_default_ctx(p,1);V=fq_default_poly_ctx(K);rec=[];cnt=0
 for ft,ex in factors(H):
  assert ex==1;F,W,ip,th=extend(K,V,V(list(map(int,ft.coeffs()))));X=W.gen();aa,bb=[ev(z,W,th,X) for z in cd[:2]]
  if fib is not None:qu,hm=fib(fr,i,e,p,v,u,F,W,th);assert qu==aa and hm==bb
  piv=aa[2] if aa.degree()==2 else bb[2];assert not piv.is_zero();GG=aa.gcd(bb);assert GG.degree()==1;wt=int(piv.norm())%p
  for fz,me in factors(GG):
   assert me==1;S,Z,jp,z=extend(F,W,fz);r0=jp(th);t0,*pp=[ev(k,Z,r0,z)[0] for k in cd[2:]];G=1+t0
   for a,b in itertools.combinations(pp,2):G*=a-b
   assert not G.is_zero() and pp[i]==t0-e*u and pp[-2]==t0-(1-e)*u and pp[-1]==t0-2*u;gg=1/(1+t0);h=G*(site or physical)(fr,i,e,p,v,u,S,Z,gg,pp);assert not h.is_zero();wt=wt*int(h.norm())%p;cnt+=ft.degree()*fz.degree()
  assert wt;rec.append((ft,wt))
 assert cnt==de;print('complete sole matched terminal and late copied silent eighth',fr,i+2,'ninth' if e else 'last',p,v,u,'true parent and full joint fifth fields',de,cnt,flush=True);return H,rec
