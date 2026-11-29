from projection import *
from flint import fmpq_poly as P,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
zero=P([]);one=P([1])
def fourthfield(poly,n,vv):
 dd=poly.to_dict();out=[]
 for i in range(poly.degrees()[1]+1):
  aa={k[2]:z for k,z in dd.items() if k[1]==i and k[3]==0};bb={k[2]:z for k,z in dd.items() if k[1]==i and k[3]==1}
  pp=lambda co:P([co.get(j,0) for j in range(max(co,default=-1)+1)])
  out.append((pp(aa)+vv*(pp(bb)%n))%n)
 return out
def trim(f):
 while f and not f[-1]:f.pop()
 return f
def inverse(q,n):
 u,x,_=(q%n).xgcd(n);assert u==one;return x%n
def mon(q,n):
 q=trim(list(q))
 if not q:return []
 u=inverse(q[-1],n);return [a*u%n for a in q]
def dm(a,b,n):
 a=trim(list(a));assert b[-1]==one;qq=[zero]*max(0,len(a)-len(b)+1)
 while len(a)>=len(b):
  j=len(a)-len(b);v0=a[-1];qq[j]=v0
  for i,h in enumerate(b):a[i+j]=(a[i+j]-v0*h)%n
  trim(a)
 return qq,a
def gc(a,b,n):
 a,b=trim(list(a)),trim(list(b))
 while b:
  b=mon(b,n);a,b=b,dm(a,b,n)[1]
 return mon(a,n)
@lru_cache(None)
def necessary():
 hh,_,_=heads('arithmetic','total');A,B,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=geom('arithmetic');B0=red(J*P2+RR*F);e2=red((s-A)*(s-B));ht=exact(ress(Q,MT,0),e2**2);hx=exact(ress(Q,B0,0),e2**2);fp=exact(F2,e2)
 r0,r1=earlier().projected((fp,hh));return hh,ht,hx,fp,H,St,list(map(P,(r0,r1)))
def reduce_at(q,p):
 return nmod_poly([int(k.p)*pow(int(k.q),-1,p) for k in q.coeffs()],p)
def run(rear,include_large=False):
 hh,ht,hx,fp,H,St,(r0,r1)=necessary();p0,p1=newplanes(rear); coords,fac=study(rear);A,B,C,D=map(P,coords)
 for ff,j in fac:
  n=P(ff);n=n/n.leading_coefficient();d0=n.degree()
  if d0 in (22,56,60) and not include_large:continue
  if d0==2:
   assert not any(k[3] for k in St.to_dict()) and all(not z for z in fourthfield(St,n,zero));print('exact ordinary terminal exclusion',rear,d0,n,flush=True);continue
  a,b,c,d=(x%n for x in (A,B,C,D));a,b=(a,b) if b else (c,d);assert b
  # Prefer short oriented relation in the proper head-F2 projection.
  if r1%n:
   v0=(-r0*inverse(r1,n))%n
   assert not (a+b*v0)%n and not (c+d*v0)%n
  else:v0=((-a)*inverse(b,n))%n
  assert not (a+b*v0)%n and not (c+d*v0)%n and v0*v0%n==P([2]);q0=trim(fourthfield(hh,n,v0));fq=trim(fourthfield(fp,n,v0));assert q0 and fq
  print('orient, finite original grades',rear,d0,j,len(q0)-1,len(fq)-1,'slope bit size',max([abs(int(x)).bit_length() for x in v0.numer().coeffs()]),flush=True)
  paid=[]
  # The only saturation factor used is the original degree-two numerator of T,
  # divided by s-A, s-B. All its zeros violate the physical quad-leading coefficient.
  while True:
   co=gc(q0,fq,n)
   if len(co)<2:break
   q0,rm=dm(q0,co,n);assert not rm;paid.append(len(co)-1)
  assert paid==([1] if j in (1,2,4) else [1,1]) and len(q0)==(15 if j==1 else 14)
  print('source-paid leading degeneracies',rear,d0,j,paid,'regular fourth grade',len(q0)-1,flush=True)
  for p in (1129,3001):
   nn=reduce_at(n,p); assert nn.degree()==d0;factors=nn.factor()[1];rr=[]
   for fa,e in factors:
    K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in fa.coeffs()]));poly=fq_default_poly_ctx(K);t=K.gen()
    def cv(co):
     q=reduce_at(co,p)%fa;return poly([K(int(a)) for a in q.coeffs()])(t)
    def lift(ls):return poly([cv(u) for u in ls])
    V=cv(v0);Vgt=int(str(V)) if V in (K(int(sqrt_mod(2,p))),K(-int(sqrt_mod(2,p)))) else None
    assert Vgt is not None
    def ev(q):
     dd=mod(q,p,Vgt).to_dict();return poly([sum((int(a)*t**k for (j,i2,k),a in dd.items() if i==i2),K.zero()) for i in range(q.degrees()[1]+1)])
    g0=lift(q0);assert g0.degree()==len(q0)-1
    g1=g0.gcd(ev(p0)).gcd(ev(p1));g2=g1.gcd(ev(ht)).gcd(ev(hx));assert g1.degree()==g2.degree()==0;rr.append((fa.degree(),g1.degree(),g2.degree()))
   print('regular fourth residual profile',rear,d0,j,p,sorted(set(rr)),'all residue count',len(rr),flush=True)
def large():
 hh,ht,hx,fp,H,St,(r0,r1)=necessary();r,sb=newplanes('arithmetic');A,B,*_=geom('arithmetic')
 xy,fac=study('arithmetic');C,Pb,G,Rb=map(P,xy)
 for ff,mul in fac:
  n=P(ff);n=n/n.leading_coefficient();d0=n.degree()
  if d0 not in (22,56,60):continue
  vden,vmnum=Pb%n,C%n
  if not vden:vden,vmnum=Rb%n,G%n
  assert vden and not ((vden*vden)*2-vmnum*vmnum)%n
  def exact_zero_const(z):
   s0=fourthfield(z,n,zero);s1=fourthfield(z,n,one);assert len(s0)==len(s1)==1
   return not (vden*s0[0]-vmnum*(s1[0]-s0[0]))%n
  excheck=[not(vden*(r0%n)-vmnum*(r1%n))%n, *[exact_zero_const(z) for z in (op(fp,1,2),op(hh,1,15),ev(fp,1,A),ev(fp,1,B),ev(fp,1,g),St,g-B)]]
  assert excheck==[True]+[False]*7;print('genuine F2/first head fourth exists not at a paid gap',d0,flush=True)
  assert not ((vden*(G%n)-vmnum*(Rb%n))%n) and not ((vden*(C%n)-vmnum*(Pb%n))%n)
  for p in (1129,3001):
   allres=[];nn=reduce_at(n,p);assert nn.degree()==d0
   V=int(sqrt_mod(2,p));co=[reduce_at(q,p) for q in (C,Pb,G,Rb)];vv=[]
   for v0 in (V,-V):
    zr=[mod(z,p,v0).to_dict() for z in (hh,r,sb,ht,hx,fp)];a,b,c,d=co;factors=nn.factor()[1]
    for kk,e in factors:
     if (a+v0*b)%kk or (c+v0*d)%kk:continue
     K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in kk.coeffs()]));T=K.gen();sring=fq_default_poly_ctx(K);nnS=[]
     for dz in zr:
      ls=[K.zero()]*(max(k[1] for k in dz)+1)
      for (j,i,k),z in dz.items():ls[i]+=int(z)*T**k
      nnS.append(sring(ls))
     h,x,y,z,w,fp0=nnS;assert h.degree()==15
     e0=h.gcd(x).gcd(y);ef=e0.gcd(z).gcd(w);allres.append((kk.degree(),e0.degree(),ef.degree(),e0.gcd(fp0).degree()));vv.append(str(kk))
   assert len(set(vv))==len(nn.factor()[1]) and all(rank==1 and art==1 for _,rank,_,art in allres);print('all raw fourth ranks',d0,p,sorted(set(allres)),len(allres),flush=True)

def portable(rear):
 import ast
 (a,b,c,d),_=study(rear);p=1129;a,b,c,d=[nmod_poly([int(u) for u in z.coeffs()],p) for z in (a,b,c,d)]
 path=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8PureCubicArithmeticSilentFourth.lean';lines=path.read_text().splitlines()
 for suffix,v0 in (('Pos',406),('Neg',-406)):
  x,y=a+v0*b,c+v0*d;h=x.gcd(y);A,B=x//h,y//h;g,U,V=A.xgcd(B)
  assert h*A==x and h*B==y and g==1 and A*U+B*V==1
  tag=rear+suffix;row=next(z.split(' := ')[1] for z in lines if z.startswith('private def '+tag+' : List (List Nat) := '))
  def packed(u):
   ls=[int(z) for z in u.coeffs()];return [sum(v*(2**36)**j for j,v in enumerate(ls[i:i+32])) for i in range(0,len(ls),32)]
  assert ast.literal_eval(row)[:4]==[packed(u) for u in (A,B,U,V)]
  print('complete split-place Bezout, common grade and quotient grades',tag,h.degree(),A.degree(),B.degree(),flush=True)
if __name__=='__main__':
 for rear in ('star','arithmetic'):
  portable(rear);run(rear)
 large()
