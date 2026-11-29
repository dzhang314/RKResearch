from model import *
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
zero=P([]);one=P([1])
def sco(z):
 z=strip(z);d={}
 for (q,j,e,a,b),v in z.to_dict().items():d.setdefault(j,{})[e]=v
 return [P([d.get(k,{}).get(j,0) for j in range(max(d.get(k,{-1:0}))+1)]) for k in range(z.degrees()[1]+1)]

def ring(n):
 def trim(q):
  while q and not q[-1]:q.pop()
  return q
 def den(q):
  d,x,_=q.xgcd(n);assert d==one;return x%n
 def mon(q):
  q=trim([z%n for z in q]);return [(z*den(q[-1]))%n for z in q] if q else []
 def div(q,f):
  q=trim([z%n for z in q]);f=mon(f)
  while q and len(q)>=len(f):
   c=q[-1];k=len(q)-len(f)
   for j,b in enumerate(f):q[k+j]=(q[k+j]-c*b)%n
   q=trim(q)
  return q
 def gc(q,f):
  q,f=trim([z%n for z in q]),trim([z%n for z in f])
  while f:q,f=f,div(q,f)
  return mon(q)
 return gc

@lru_cache(None)
def planes(mode,rear):
 f,nt,dt,W,_=weightfront(mode)
 b=starback('star',4) if rear=='star' else arback('star',4)
 w=wstar(mode) if rear=='star' else ward(mode)
 f,b,w=map(strip,(f,b,w));p1=unip(ress(f,b,1));p2=unip(ress(f,w,1));h=p1.gcd(p2)
 assert (p1.degree(),p2.degree(),h.degree())=={('gap','star'):(204,387,39),('contact','star'):(184,507,33),('gap','arithmetic'):(722,903,134),('contact','arithmetic'):(642,1183,124)}[mode,rear]
 print('original finite parents, common diagonal',mode,rear,p1.degree(),p2.degree(),h.degree(),[(n.degree(),e) for n,e in h.factor()[1]],flush=True)
 return (p1,p2,h),(f,b,w,nt,dt,W)
def receipt(mode,rear):
 (f,g,h),_=planes(mode,rear);p=1129
 a,b=f//h,g//h;assert a*h==f and b*h==g
 a,b=a/a.leading_coefficient(),b/b.leading_coefficient()
 cv=lambda z:nmod_poly([int(v.p)*pow(int(v.q),-1,p) for v in z.coeffs()],p)
 A,B=map(cv,(a,b));D,U,V=A.xgcd(B)
 assert (A.degree(),B.degree())==(a.degree(),b.degree()) and D==1 and A*U+B*V==1
 seq=[[int(z) for z in r.coeffs()] for r in (A,B,U,V)]
 import ast
 raw=(Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8PureCubicStarSilentFourth.lean').read_text()
 tag=mode+rear.title();yy=next(z.split(' := ')[1] for z in raw.splitlines() if z.startswith('private def '+tag+' : List (List Nat) := '))
 assert ast.literal_eval(yy)[:4]==seq
 print('complete original cofactor Bezout',tag,'quotient grades',A.degree(),B.degree(),flush=True)
def lift(mode,rear,p=1129):
 (x,z,nn),(f,b,w,nt,dt,W)=planes(mode,rear)
 A,B,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=geom('star');data=[sco(a) for a in (f,b,w)];gx=[('F2',sco(F2)),('H4',sco(H)),('t+1',sco(g+1)),('S(t)',sco(St)),('yden',sco(dt)),('s=A/B',sco(red((s-A)*(s-B)))),('s=t',sco(s-g)),('s=y',sco(s*dt-nt)),('S(y)',sco(evalratio(S,nt,dt)))]
 for n,e in nn.factor()[1]:
  n=n/n.leading_coefficient();gc=ring(n);mon=lambda pp:gc(pp,[])
  def quotient(a,b):
   q=[P([])]*max(0,len(a)-len(b)+1);a=list(a)
   while a and len(a)>=len(b):
    j=len(a)-len(b);q[j]=a[-1]
    for i,h in enumerate(b):a[j+i]=(a[j+i]-q[j]*h)%n
    while a and not a[-1]:a.pop()
   assert not a;return q
  f0=mon(list(data[0]));assert f0
  steps=[]
  for lab,h in gx:
   zn=[v0%n for v0 in h]
   if not any(zn):f0=[];steps.append((lab,'identically'));break
   while True:
    co=gc(list(f0),list(zn))
    if len(co)<=1:break
    f0=quotient(f0,co);steps.append((lab,len(co)-1))
  if len(f0)<2:print('all fourths charged',mode,rear,n.degree(),e,steps,flush=True);continue
  nmp=nmod_poly([int(c.p)*pow(int(c.q),-1,p) for c in n.coeffs()],p);assert nmp.degree()==n.degree()
  for fa,_ in nmp.factor()[1]:
   K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in fa.coeffs()]));C=fq_default_poly_ctx(K);t=K.gen();Y=C.gen()
   def vz(x):
    cc=nmod_poly([int(k.p)*pow(int(k.q),-1,p) for k in x.coeffs()],p)%fa;return C([K(int(h)) for h in cc.coeffs()])(t)
   pol=lambda a:C([vz(xx) for xx in a]);reg=pol(f0);assert reg.degree()==len(f0)-1
   gg=reg.gcd(pol(data[1])).gcd(pol(data[2]));assert gg.degree()==0,(mode,rear,n.degree(),steps,gg.degree())
  print('nonconstant paid regular fourth eliminated',mode,rear,n.degree(),e,steps,'grade',len(f0)-1,'modulus',p,flush=True)

if __name__=='__main__':
 for mode,rear in product(('gap','contact'),('star','arithmetic')):
  receipt(mode,rear)
  for p in (1129,3001):lift(mode,rear,p)
