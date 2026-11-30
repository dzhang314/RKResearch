"""Exact three-head interpolation determinant, independent fifth-cross curve and complete source fiber."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
parent=here.parent/'sdirk-eight-mixed-quintic-regular-arithmetic-zero-denominator-ghost-weight-independent-eighth'
sys.path.insert(0,str(parent))
from ghost import ordered,ratioforms,zrows,det,root,fv,NP,QP,Q,f,lru_cache,reduce,combinations,sha256
from gates import spec,uni,vinit
from cells import combine
from parents import physical
from iso_receipt import keep
PL=((977,221,871,695,231),(2711,2504,1739,438,411))
GP=((1783,79,191),(1129,203,238))

@lru_cache(None)
def originals():
 q,K,_,_,r90,h180=ordered()
 J=f.geometry('arithmetic')[0][-2];s=f.ss;v=f.tt
 C=f.rd((s-2+2*v)*(s*s-(6+8*v)*s+Q(237,17)+Q(380,17)*v))
 a=f.rd(q.resultant(J,5));P=f.div6(a,C);assert f.rd(P*C)==a
 K0=f.shrink(K);P0=f.shrink(P)
 assert (K0.degrees()[2:],P0.degrees()[2:])==((9,0,3),(4,0,3))
 r39=f.shrink(f.rd(K.resultant(P,4)));assert r39.degrees()[2:]==(39,0,0)
 z=f.red(r39*f.sign_t(r39));d=z.to_dict()
 assert all(i==j==t==s==0 for (i,j,g,t,s) in d)
 a=QP([d.get((0,0,i,0,0),0) for i in range(79)])
 co,fac=a.factor();assert len(fac)==1 and fac[0][0].degree()==78 and fac[0][1]==1 and a==fac[0][0]*co
 h=fac[0][0].numer();ss=[h,h.derivative()];assert h[0]!=0
 while True:
  z=-(QP(ss[-2])%QP(ss[-1]))
  if z.is_zero():break
  y=z.numer();ss.append(y//y.content())
 var=lambda a:sum(x!=y for x,y in zip(a,a[1:]));sg=lambda x:1 if x>0 else -1
 counts=[var([sg(F.leading_coefficient())*((-1)**F.degree() if b<0 else 1) if b else sg(F[0]) for F in ss if b or F[0]]) for b in (-1,0,1)]
 assert len(ss)==79 and counts==[58,58,20]
 print('original K and paid fifth-cross grades (9,3), (4,3); ordered resultant degree 39; rational norm irreducible 78; Sturm',counts,'0 negative and 38 positive',flush=True)
 return q,J,C,K,P,r39,h,r90,h180

def globaltests(special,p,v,u,initial=None):
 planes,cuts=special;_,_,_,_,_,r39,_,r90,h180=originals()
 rho1=uni(spec(r39,p,v,u,True),p);hh=NP(list(reversed([int(a)%p for a in h180.coeffs()])),p);rho0=uni(spec(r90,p,v,u,True),p).gcd(hh)
 assert (rho1.degree(),rho0.degree())==(39,90) and rho0.gcd(rho1)==1
 for i,(S,expected,ls) in enumerate(zip(cuts,(rho1,rho1*rho0),((584,800),(759,1128)))):
  A,B=[uni(S.resultant(q,1),p) for q in planes];co=A.gcd(B)
  assert co==expected*pow(int(expected.leading_coefficient()),-1,p) and (A.degree(),B.degree())==ls
  if i and initial is not None:assert int(B.leading_coefficient())==int(spec(initial,p,v,u).to_dict().get((0,0),0))
  # Primary is the full-degree companion: 800 nominal for P, 1140-12 for K.
  aa,ar=divmod(A,co);bb,br=divmod(B,co);assert ar.is_zero() and br.is_zero()
  keep('p'+str(p)+'global'+('Cross' if not i else 'Shape'),p,bb,aa)
  print('global fixed-height grades, paid reduced gcd and primary lead',p,i,ls,co.degree(),int(B.leading_coefficient()),flush=True)

def locals(planes,vec,trial):
 q,J,C,K,P,r39,h,_,_=originals()
 for p,g,v,s,yclosed in PL:
  x=NP([0,1],p);hh=NP([int(a)%p for a in h.coeffs()],p)
  assert hh.degree()==78 and hh.gcd(hh.derivative())==1 and int(hh(g))==0
  vs=[int(a) for a,e in (2*x*x-1).roots()];us=sorted(int(a) for a,e in (x**3-4*x*x-x+2).roots());assert set(vs)=={v,p-v} and len(us)==3
  assert int(fv(r39,p,v,0,g)[0])==0 and int(fv(r39,p,p-v,0,g)[0])!=0
  a,b=[fv(z,p,v,0,g) for z in (K,P)];assert (a.degree(),b.degree())==(3,3) and a.gcd(b)==x-s
  qq,j=[fv(z,p,v,0,g,s) for z in (q,J)];assert (qq.degree(),j.degree())==(2,1) and qq.gcd(j)==x-yclosed
  ys=sorted(int(a) for a,e in qq.roots() if e==1);assert len(ys)==2 and yclosed in ys;y=next(yy for yy in ys if yy!=yclosed)
  A,B=(2+2*v)%p,(3+4*v)%p;iv=lambda a:pow(int(a),-1,p);L=lambda c:sum(int(Q(a).p)*iv(Q(a).q)*pow(c,k,p) for k,a in enumerate(f.L4))%p;assert L(g*A) and L(g*B)
  print('H78 regular place',p,'gamma,v,s,singular y,other y',g,v,s,yclosed,y,'s grades 3/3, y grades 2/1',flush=True)
  for idx,u in enumerate(us):
   for i,vi in enumerate((p-v,v)):
    a,b=planes(p,vi,u,g);assert (a.degree(),b.degree())==(41,68) and a.gcd(b)==(x-s if i else 1)
    if i:
     a,ar=divmod(a,x-s);b,br=divmod(b,x-s);assert ar.is_zero() and br.is_zero()
    keep('p'+str(p)+'clock'+str(idx)+str(i),p,a,b)
   H5,J0,D,Hs=trial(p,v,u,g,s,yclosed);Cs=int(fv(C,p,v,u,g,s,yclosed)[0]);term=(1-g)%p;prev=(term-u*g)%p
   assert len(set((g*A%p,g*B%p,g*s%p,g*yclosed%p,term,prev)))==6 and (Hs*H5*D*Cs*g)%p!=0 and J0==0
   M=vec(p,v,u,g,s,y);diff=[det(*rows) for rows in combinations(M,3)];assert diff[0].degree()==3
   a,b,m=combine(diff,p);keep('p'+str(p)+'actual'+str(idx),p,a,b)
   print('suffix',p,u,'all original divided pads units at singular J; other fifth full cubic ratio, coprime mixture',m,flush=True)

def canonical():
 orig=originals();cs=physical();js,P=[f.shrink(z) for z in orig[3:5]];init=vinit(js,cs[1],12)
 print('original gamma-adic valuation 12, initial number-field coefficient SHA256',sha256(str(init).encode()).hexdigest(),flush=True)
 for p,v,u in GP:
  globaltests(([spec(z,p,v,u,True) for z in cs],[spec(z,p,v,u,True) for z in (P,js)]),p,v,u,init)
 def trials(p,v,u,g,s,y):
  _,(_,_,H,D,J,h)=ratioforms()
  return tuple(int(fv(z,p,v,u,g,s,y)[0]) for z in (h,J,D,H))
 locals(lambda p,v,u,g:[fv(z,p,v,u,g) for z in cs],zrows,trials)
