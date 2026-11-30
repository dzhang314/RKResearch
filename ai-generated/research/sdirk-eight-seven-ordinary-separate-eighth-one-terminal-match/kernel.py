import sys,itertools
from pathlib import Path
r=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(r/'sdirk-eight-seven-ordinary-silent-eighth-at-late-clock-one-match'))
from lateone import *
from fifth_graph import invc
def mul(*es):
 v=iY
 for e in es:v=rd(v*e)
 return v
def leg(p,U):
 return [iY,rd(p-U/2),rd(p*p-p*U+U**2/6),rd(p**3-3*p*p*U/2+3*p*U**2/5-U**3/20),rd(p**4-2*p**3*U+9*p*p*U*U/7-2*p*U**3/7+U**4/70)]
def cr(a,b):return [rd(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]) for i in range(3)]
def divt(a,b):
 kb=b.degrees()[3];iv=invc(cz(b,3,kb));q=zY
 while a and a.degrees()[3]>=kb:
  j=a.degrees()[3]-kb;h=rd(cz(a,3,j+kb)*iv)*rr**j;q+=h;a=rd(a-h*b)
 return q,a
def res2(q,C):
 a,b,c=[cz(q,5,k) for k in (2,1,0)];n=C.degrees()[5];print('res2',q.degrees()[3::2],C.degrees()[3::2],flush=True);v=[iY]
 for i in range(n):v.append(rd(v[-1]*a))
 P=zY;R=rd(v[n-1]*cz(C,5,0));y,z=iY,zY
 for i in range(1,n+1):
  h=rd(cz(C,5,i)*v[n-i]);P=rd(P+h*y);R=rd(R+h*z);y,z=rd(a*z-b*y),rd(-c*y)
 v0=rd(mul(a,R,R)-mul(b,P,R)+mul(c,P,P));qu,rem=divt(v0,v[n-1]);assert not rem;return qu
def ti(q,U,s,y):
 w=zY
 for (i,j,k,l,h,b),z in q.to_dict().items():
  assert not l;w=rd(w+z*tt**i*uu**j*U**(4-k)*s**h*y**b)
 return w
def divpads(P,gs):
 removed=[]
 for q in gs:
  if q.degrees()[5]!=0 or q.degrees()[3]!=1:continue
  mon=rd(q*invc(cz(q,3,1)));root=rd(-cz(mon,3,0));k=0
  while P and Az(P,3,root)==0:P=qmon(P,mon,3);k+=1
  if k:removed.append((str(mon),k))
 return P,removed
@lru_cache(None)
def source7(fr,i,e):
 ch,o=geometry(fr);A,B,m,ha,hb,H=o[:6];t=(A,B)[i]+e*uu if i<2 else rr;U=1+t;s=rr if i<2 else (t-e*uu if i==2 else yy);y=yy if i!=3 else t-e*uu;pe=[A,B,s,y,t-(1-e)*uu];r=t-2*uu;d=pe[i];q=ti(ch[4],U,s,y)
 E,PA=[ti(z,U,s,y) for z in (ch[0],ch[2])];num=[ha,hb,Az(H,4,s),rd(E*Az(H,4,y)-mul((y-A)*(y-B)*(y-s),PA))];den=[iY,iY,iY,E];idx=[j for j in range(4) if j!=i];a,b,h=idx;assert b<3;M=msm(pe,U,3);W=[msm([k for l,k in enumerate(pe) if l!=j],U,3) for j in range(5)];R=[]
 for k in range(3):R.append(rd(sum(mul(num[idx[j]],den[idx[(j+1)%3]],den[idx[(j+2)%3]],pe[idx[(j+1)%3]]-pe[idx[(j+2)%3]],W[idx[j]][k]) for j in range(3))))
 ff=cr(M,R);ws=[rd(sum(mul(f,x) for f,x in zip(ff,p))) for p in W];V=[rd(mul(pe[b]-x,num[a],ws[a])+mul(x-pe[a],num[b],ws[b])) for x in pe];le=[leg(p,U) for p in pe];l=[z[-1] for z in le];k=[rd(sum(mul(B,U**(6-2*j),z[j],le[i][j]) for j,B in enumerate((1,12,180,2800)))) for z in le];J=rd(l[a]*k[b]-l[b]*k[a]);ba=rd(mul(num[a],V[a],k[b])-mul(num[b],V[b],k[a]));bb=rd(mul(l[a],num[b],V[b])-mul(l[b],num[a],V[a]));bf=[rd(mul(ba,z)+mul(bb,f)) for z,f in zip(l,k)];C=rd(mul(J,num[h],V[h])-mul(den[h],bf[h]));D=rd(mul(pe[b]-pe[a],bf[-1],ws[-1])-mul(J,V[-1],V[-1]))
 pads=[U]+[aa-bb for aa,bb in itertools.combinations([*pe,r],2)];cut=[]
 for l in pads:
  if l.degrees()[5]!=1:continue
  mon=rd(l*invc(cz(l,5,1)));root=rd(-cz(mon,5,0));j=0
  while C and not Az(C,5,root):C=qmon(C,mon,5);j+=1
  if j:cut.append((str(mon),j))
 assert len(cut)==2 and all(j==2 for f,j in cut);print('original bivariate paid distinct singleton gaps',fr,i+2,e,cut,flush=True)
 print('built',fr,i,e,[(f.degrees()[3],f.degrees()[5]) for f in (q,C,D,J)],flush=True)
 P=res2(q,C);de=P.degrees()[3];P,rem=divpads(P,[U]+[a-b for a,b in itertools.combinations([*pe,r],2)]);assert len(rem)==1 and rem[0][1]==6 and P.degrees()[3]==((28 if fr=='star' else 30) if i<2 else ((96 if fr=='star' else 98) if i==2 else 60)); assert rd(ch[4]*o[6])==rd(ch[2]*ch[1]-ch[3]*ch[0]) and gcds(o[7],o[8])==1
 print('separate eighth, matched endpoint, complete paid projection',fr,i+2,e,de,P.degrees()[3],rem,flush=True);return P,q,C,D,t,pe,ch,o,J
def null3(S,M):
 def det(x):
  return x[0][0]*(x[1][1]*x[2][2]-x[1][2]*x[2][1])-x[0][1]*(x[1][0]*x[2][2]-x[1][2]*x[2][0])+x[0][2]*(x[1][0]*x[2][1]-x[1][1]*x[2][0])
 return [(-1)**j*det([[x for k,x in enumerate(z) if k!=j] for z in M]) for j in range(4)]
def test(fr,i,e,p,v,u,S,Z,t,ps,ch,o):
 U=1+t;r=t-2*u
 assert not U.is_zero()
 gap=U
 for a,b in itertools.combinations([*ps,r],2):gap*=a-b
 assert not gap.is_zero()
 g=1/U;A,B,s,y=ps[:4];ys=lambda q:val(mod(q,p,v,u),Z,g,s,y)[0];ea,et,pa,pt=map(ys,ch[:4]);d4=ys(o[6]);j=(y-A)*(y-B)*(y-s)
 assert not d4.is_zero()
 piv=ea if not ea.is_zero() else et;assert not piv.is_zero()
 hy=H4(y,A,B)-j*(pa/ea if not ea.is_zero() else pt/et);assert (ea*(hy-H4(y,A,B))+j*pa).is_zero() and (et*(hy-H4(y,A,B))+j*pt).is_zero();m=S(0) if fr=='star' else S(1+6*v)/2;hs=[(A-1)/2,(B-1-m)/2,H4(s,A,B),hy];pe=[g*x for x in ps];D=pe[i];idx=[k for k in range(4) if k!=i];X=Z.gen();L4=lambda x:x**4-2*x**3+9*x*x/7-2*x/7+S(1)/70
 def ls(x):return [S(1),x-S(1)/2,x*x-x+S(1)/6,x**3-3*x*x/2+3*x/5-S(1)/20]
 ker=lambda x:sum((k*a*b for k,a,b in zip((1,12,180,2800),ls(x),ls(D))),S(0))
 mat=[[L4(pe[j]),ker(pe[j]),-hs[j],-hs[j]*pe[j]] for j in idx];bv=null3(S,mat)
 rk=next((h for h in bv if not h.is_zero()),None);assert rk is not None
 bf=lambda z:bv[0]*L4(z)+bv[1]*ker(z);vf=lambda z:bv[2]+bv[3]*z;assert all(bf(pe[j])==hs[j]*vf(pe[j]) for j in idx)
 N=Z.one()
 for a in pe:N*=X-a
 rr=[[I(X**j*N) for j in (2,1,0)]+[S(0)]];w=[[I(X**j*(N//(X-a))) for j in (2,1,0)] for a in pe]
 for j in idx:rr.append([hs[j]*a for a in w[j]]+[-vf(pe[j])])
 end=pe[-1];bdd=bf(end);vdd=vf(end);rr.append([bdd*a for a in w[-1]]+[-vdd**2]);kk=S(1+2*u-u*u);k=kk/2 if e else 2/kk
 # End c9 matched -> h_d=k h_unmatched /2; if c10 matched use 2/k.
 rr.append([hs[i]*k*bdd*a for a in w[i]]+[bf(D)*vdd-(hs[i]*vdd+k*bdd)*vf(D)])
 for ij in itertools.combinations(range(6),4):
  det=minor(S,[rr[j] for j in ij])
  if not det.is_zero():return gap*d4*piv*rk*det
 raise AssertionError('all six necessary shape/barycentric/double rows have deficient rank')
def run(fr,i,e,p,v,u,raw=None,fib=None,site=None):
 assert (2*v*v-1)%p==0 and (4*v)%p and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p
 P,q,C,D,t,pe,ch,o,J=source7(fr,i,e);H=modrr(P,p,v,u);assert H.degree()==P.degrees()[3];H=H/H.leading_coefficient()
 if raw is not None:assert raw/raw.leading_coefficient()==H
 base=H//H.gcd(H.derivative());base=base/base.leading_coefficient();assert base.gcd(base.derivative())==1 and H%base==0 and base**6%H==0
 exd=(25 if fr=='star' else 26) if i<2 else ((85 if fr=='star' else 86) if i==2 else 60);assert base.degree()==exd
 cs=[rdz(z,p,v,u) for z in [q,C,D,t]+pe];K=fq_default_ctx(p,1);V=fq_default_poly_ctx(K);rec=[];nn=0
 for ft,em in factors(base):
  assert em==1;F,W,ip,th=extend(K,V,V(list(map(int,ft.coeffs()))));X=W.gen();eq=[ev(v,W,th,X) for v in cs[:3]]
  if fib is not None:assert fib(fr,i,e,p,v,u,F,W,th)==eq
  pp=next((a.leading_coefficient() for a,f in zip(eq,(q,C,D)) if a.degree()==f.degrees()[5]),None);assert pp is not None;w=int(pp.norm())%p;gg=eq[0].gcd(eq[1]).gcd(eq[2]);assert gg.degree()==1
  for f,ex in factors(gg):
   assert ex==1;S,Z,jp,z=extend(F,W,f);T=jp(th);t0,*ps=[ev(k,Z,T,z)[0] for k in cs[3:]];u0=(site or test)(fr,i,e,p,v,u,S,Z,t0,ps,ch,o);assert not u0.is_zero();w=w*int(u0.norm())%p;nn+=ft.degree()*f.degree()
  assert w;rec.append((ft,w))
 assert nn==exd;print('separate eighth; all actual double-kernel/calibrated cardinal matrix ranks four',fr,i+2,'ninth' if e else 'last',p,v,u,'full and supported clock fields',H.degree(),base.degree(),nn,flush=True);return base,rec
