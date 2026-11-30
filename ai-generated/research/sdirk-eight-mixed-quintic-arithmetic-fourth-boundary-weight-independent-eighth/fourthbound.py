"""An original rank-pivot diagonal and the exact common norm of both fourth-boundary heights."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent;prev=here.parent/'sdirk-eight-mixed-quintic-arithmetic-fifth-legendre-pivot-weight-independent-eighth';sys.path.insert(0,str(prev))
from fifthpivot import *
from fourth_receipts import keep
red=f.red
PL=((631,436,47,326),(953,126,246,401))
def linear_remainder(d,F):
 a,b,c=[f.coeff(d,4,i) for i in (2,1,0)];m=F.degrees()[4];fs=[f.coeff(F,4,i) for i in range(m,-1,-1)];r,s=fs[:2];pw=f.one
 for w in fs[2:]:pw=red(pw*a);r,s=red(a*s-b*r),red(pw*w-c*r)
 return r,s,pw
def quadratic_resultant(d,F):
 r,s,pw=linear_remainder(d,F);a,b,c=[f.coeff(d,4,i) for i in (2,1,0)]
 return f.divK(red(c*r*r-b*r*s+a*s*s),pw)
def uf(z,i,j=0):
 ds=z.to_dict();return QP([ds.get((i,j,k,0,0),0) for k in range(1+z.degrees()[2])])
def norm(z):
 m=[[f.coeff(red(z*f.u**i),1,j) for j in range(3)] for i in range(3)];y=red(det(*m));rr=red(y*f.sign_t(y));assert rr.degrees()[0:2]==(0,0);return uf(rr,0)
@lru_cache(None)
def rank():
 re,ge=f.geometry('arithmetic');q,J,rs=re[4:7];A,B,m,ha,hb,H,D,RA,RT,l=ge[:10];g,s,y=f.gg,f.ss,f.yy;rd=f.rd;lev=lambda p,Z:ley(p,rd(g*Z));lc=rd(((B-y)*lev(f.L3,A)*invc(ha)+(y-A)*lev(f.L3,B)*invc(hb))*invc(rd(B-A)));ex=rd((y-A)*(y-B));H5=rd(J*f.Az(H,4,y)-ex*(y-s)*rs);wy=f.div6(rd(J*lev(f.L3,y)-lc*H5),ex);ws=f.Az(f.div6(rd(lev(f.L3,y)-lc*f.Az(H,4,y)),ex),5,s);delta=rd(H5*ws-H*wy);Y=f.qres(q,delta);d=f.shrink(D);n=quadratic_resultant(d,Y);a,b=uf(n,0),uf(n,1);full=a*a-b*b/2;cn,fa=full.factor();assert sorted((w.degree(),e) for w,e in fa)==[(1,16),(8,1),(16,1),(32,1),(144,1)] and reduce(lambda x,t:x*t[0]**t[1],fa,QP([cn]))==full
 h=next(w for w,e in fa if w.degree()==144);assert b.gcd(h)==1;sg=lambda a:1 if a>0 else -1;var=lambda seq:sum(a!=b for a,b in zip(seq,seq[1:]));seq=[h.numer(),h.numer().derivative()]
 while True:
  k=-(QP(seq[-2])%QP(seq[-1]))
  if k.is_zero():break
  k=k.numer();seq.append(k//k.content())
 xs=[var([sg(w.leading_coefficient())*((-1)**w.degree() if j<0 else 1) if j else sg(w[0]) for w in seq if j or w[0]]) for j in (-1,0,1)]
 assert len(seq)==145 and xs==[109,106,35] and h[0]!=0;print('original fourth rank profile: d grade 2, auxiliary fifth grades 2,4, fourth resultant grade',Y.degrees()[4],'; rational norm factors 1^16,8,16,32,144; Sturm',xs,'3 negative, 71 positive diagonals',flush=True)
 return d,Y,n,h,a,b
def vals(PP):
 d,Y,_,h,a,b=rank();E,F,_=linear_remainder(d,Y);assert E.degrees()[2]==F.degrees()[2]==82;NN=[]
 for i,G in enumerate(PP):
  C,B,_=linear_remainder(d,G);cross=red(C*F-E*B)
  assert all(((uf(cross,0,j)*b-uf(cross,1,j)*a)%h).is_zero() for j in range(3))
  R=quadratic_resultant(d,G);N=norm(R).numer();N=N//N.content();NN.append(N)
  print('paid plane',i,'rank-root pseudoremainder cross degree',cross.degrees()[2],'original d-height and rational norm grades',R.degrees()[2],N.degree(),flush=True)
 h54=sources()[1].numer();res=NN[0].gcd(NN[1]);assert res==h.numer()**3*h54**4;print('whole original common rational d-height divisor degree',res.degree(),'exactly H54^4 H144^3',flush=True)
def local(planes,cut):
 d,Y,n,h,aa,bb=rank()
 for p,g,v,s in PL:
  Z=NP([0,1],p);r=NP([int(q)%p for q in h.numer().coeffs()],p);assert r.degree()==144 and r.gcd(r.derivative())==1 and int(r(g))==0;assert int(fv(n,p,v,0,g)[0])==0 and int(fv(n,p,p-v,0,g)[0])!=0
  a,b=cut(p,v,g);assert (a.degree(),b.degree())==(2,16) and a.gcd(b)==Z-s;A,ar=divmod(a,Z-s);B,br=divmod(b,Z-s);assert ar.is_zero() and br.is_zero();keep('p'+str(p)+'rank',p,A,B)
  us=sorted(int(u) for u,e in (Z**3-4*Z*Z-Z+2).roots());assert len(us)==3
  for i,vv in enumerate((p-v,v)):
   for j,u in enumerate(us):
    a,b=planes(p,vv,u,g);assert (a.degree(),b.degree())==(41,68) and a.gcd(b)==(Z-s if i else 1)
    if i:
     a,ar=divmod(a,Z-s);b,br=divmod(b,Z-s);assert ar.is_zero() and br.is_zero()
    keep('p'+str(p)+'clock'+str(i)+str(j),p,a,b)
  print('full H144 place',p,g,v,'forced singular fourth',s,'two head signs and all suffixes',us,flush=True)
def canonical():
 P=physical();vals(P);d,Y,*_=rank();local(lambda p,v,u,g:[fv(z,p,v,u,g) for z in P],lambda p,v,g:[fv(z,p,v,0,g) for z in (d,Y)])
