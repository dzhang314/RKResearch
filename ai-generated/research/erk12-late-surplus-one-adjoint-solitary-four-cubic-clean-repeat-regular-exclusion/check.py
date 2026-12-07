from itertools import permutations
from pathlib import Path
import sympy as s
import contextlib,io,runpy
base=Path(__file__).resolve().parent.parent
with contextlib.redirect_stdout(io.StringIO()):
 prior=runpy.run_path(str(base/'erk12-late-surplus-one-adjoint-solitary-four-cubic-fourth-repeat-status'/'check.py'))
sx,sy,sV=prior['x'],prior['y'],prior['V'];rr=prior['rr']
# Determinant of actual Y0 and Y2 affine rows, guard saturation in characteristic zero.
guard=s.Poly(sx*sy*(sx-1)*(sx-2)*(sy-1)*(sy-2)*(sx-sy)*sV*((sy-2)*sV-sy**2*(sy-2)**2/4)*(3*sx*sx-15*sx+20),sx,sy,sV,domain=s.QQ)
d=s.Poly(s.cancel(rr[0][0]*rr[2][1]-rr[0][1]*rr[2][0]).as_numer_denom()[0],sx,sy,sV,domain=s.QQ)
while True:
 h=d.gcd(guard)
 if h.total_degree()==0:break
 d=d.exquo(h)
AS=-36*sx**3*sy+72*sx**3+24*sx*sx*sy*sy+84*sx*sx*sy-264*sx*sx-72*sx*sy*sy+32*sx*sy+240*sx+32*sy*sy-80*sy
CS=9*sx**3*sy**4-36*sx**3*sy**3+36*sx**3*sy*sy-6*sx*sx*sy**5-15*sx*sx*sy**4+130*sx*sx*sy**3-148*sx*sx*sy*sy+24*sx*sy**5-50*sx*sy**4-84*sx*sy**3+160*sx*sy*sy-24*sy**5+92*sy**4-80*sy**3
assert d.monic()==s.Poly(AS*sV+CS,sx,sy,sV,domain=s.QQ).monic()
print("The genuine clean-repeat affine coefficient determinant, saturated by actual nonzero guards, gives exactly A(x,y)V+C(x,y)=0.")

from flint import fmpq_mpoly_ctx as Ctx,fmpq_mpoly as Poly,fmpq
ctx=Ctx.get(('y','Y','R','W'));yp,Yp,Rp,Wp=ctx.gens();one=ctx.constant(1);zero=ctx.constant(0)
class Rat:
 __slots__=('n','d')
 def __init__(self,n=0,d=1):
  if isinstance(n,Rat):assert d==1;self.n,self.d=n.n,n.d;return
  if not isinstance(n,Poly):n=one*n
  if not isinstance(d,Poly):d=one*d
  if d.is_zero():raise ZeroDivisionError('denominator')
  h=n.gcd(d);nn,dd=n//h,d//h
  assert h*nn==n and h*dd==d
  n,d=nn,dd
  z=1/d.leading_coefficient();self.n=n*z;self.d=d*z
 def __add__(self,b):
  b=Rat(b);return Rat(self.n*b.d+b.n*self.d,self.d*b.d)
 __radd__=__add__
 def __neg__(self):return Rat(-self.n,self.d)
 def __sub__(self,b):return self+-Rat(b)
 def __rsub__(self,b):return Rat(b)+-self
 def __mul__(self,b):
  b=Rat(b);return Rat(self.n*b.n,self.d*b.d)
 __rmul__=__mul__
 def __truediv__(self,b):
  b=Rat(b);return Rat(self.n*b.d,self.d*b.n)
 def __rtruediv__(self,b):return Rat(b)/self
 def __pow__(self,n):return Rat(self.n**n,self.d**n) if n>=0 else Rat(self.d**(-n),self.n**(-n))
 def __repr__(self):return f'Rat({self.n.degrees()}/{self.d.degrees()})'
 def __bool__(self):return not self.n.is_zero()
Y,y,R,W=map(Rat,(Yp,yp,Rp,Wp))
# x from first nodal primitive, then V from affine rank equation.
A0= -12*Y**3+15*Y**2*y+45*Y**2-60*Y*y-40*Y+60*y
C0=-Y*(-10*Y**3+12*Y**2*y+36*Y**2-45*Y*y-30*Y+40*y)
x=-C0/A0
A=-36*x**3*y+72*x**3+24*x*x*y*y+84*x*x*y-264*x*x-72*x*y*y+32*x*y+240*x+32*y*y-80*y
C=9*x**3*y**4-36*x**3*y**3+36*x**3*y*y-6*x*x*y**5-15*x*x*y**4+130*x*x*y**3-148*x*x*y*y+24*x*y**5-50*x*y**4-84*x*y**3+160*x*y*y-24*y**5+92*y**4-80*y**3
V=-C/A
B=lambda z:z*z*(z-2)**2/4;J=lambda z:z**3*(3*z*z-15*z+20)/48
uy=(y-2)*V;S=B(y)-uy;ky=J(y)-5*(y-x)*S/4;Qy=y*(y-1)*(y-2)*(y-x)
dv=-V*(Qy+2*S)/((y-x)*B(y));du=(y-2)*dv;dg=(y-x)*du;dk=5*(Qy+dg)/4
# polynomial multiplication in source variable X.
def mul(a,b):
 out=[Rat() for _ in range(len(a)+len(b)-1)]
 for i,u in enumerate(a):
  for j,v in enumerate(b):out[i+j]+=u*v
 return out
def scale(a,b):return [v*b for v in a]
def add(a,b):return [(a[i] if i<len(a) else Rat())+(b[i] if i<len(b) else Rat()) for i in range(max(len(a),len(b)))]
Q=[Rat(),Rat(1)]
for z in (Rat(1),Rat(2),x):Q=mul(Q,[-z,Rat(1)])
M=mul(Q,[-y,Rat(1)])
Gg=scale(mul(mul(mul([Rat(),Rat(1)],[x,Rat(-1)]),[Rat(-2),Rat(1)]),[4*V+y*y,-4*V-y]),1/(4*y*(y-1)))
Jp=[Rat(),Rat(),Rat(),Rat(fmpq(20,48)),Rat(fmpq(-15,48)),Rat(fmpq(3,48))]
Gk=add(add(Jp,scale(M,-fmpq(1,16))),scale(Q,(ky-J(y))/Qy))
G=add(scale(Gg,dk),scale(Gk,-dg));assert not G[-1]
G=G[:-1]
ev=lambda f,z:sum((a*z**j for j,a in enumerate(f)),Rat())
I=lambda f,z:sum((a*z**(j+1)/(j+1) for j,a in enumerate(f)),Rat())
assert not I(M,Y)
IG=I(G,Y)
# preserve all factors for later audit
cr=ev(M,Y)*I(G,R*Y)-ev(G,Y)*I(M,R*Y)
F=lambda z:z*(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1)
s0=W/Y;de=F(2*s0)/J(Rat(2));dx=F(x*s0)/J(x);dm=de+(y-2)*(dx-de)/(x-2)
marker=du*F(y*s0)-dm*(ky*du-uy*dk)
Delta=ky*du-uy*dk
assert Delta.n.compose(Yp,Yp,Rp,Wp).is_zero() and not Delta.d.compose(Yp,Yp,Rp,Wp).is_zero()
print("The actual pure determinant vanishes identically when y=Y under the regular substitution, so that equality is excluded.")
# All these ratios and scalar factors are genuinely nonzero at a regular candidate.
ratio_guards=[x,V,A0,A,Delta,S,x-1,x-2,x-y]
gd=[yp,Yp,yp-1,yp-2,yp-Yp,Rp,Wp]+[q for z in ratio_guards for q in (z.n,z.d)]
def sat0(f,guards):
 for gg in guards:
  assert not gg.is_zero()
  while True:
   h=f.gcd(gg)
   if h.total_degree()==0:break
   z=f//h;assert z*h==f;f=z
 return f
main={n:sat0(z.n,gd) for n,z in [('IG',IG),('cross',cr),('marker',marker)]}
# normalize only rational scalar factors, no additional polynomial factor deletion.
main={k:p/p.leading_coefficient() for k,p in main.items()}
expected={'IG':(8,24,0,0),'cross':(11,31,4,0),'marker':(8,19,0,5)}
assert {k:p.degrees() for k,p in main.items()}==expected
print("The three actual polynomial equations have exact multidegrees (8,24),(11,31,4),(8,19,5) after only proved nonzero guard saturation.")
from flint import fmpq_poly,nmod_mpoly_ctx as MC,nmod_poly as Mod
c=Ctx.get(('y','Y'))
factors={n:p.to_dict() for n,p in main.items()}
def spec(dd,r,w):
 o={}
 for (i,j,k,l),v in dd.items():o[(i,j)]=o.get((i,j),fmpq(0))+v*r**k*w**l
 return c.from_dict(o)
def univ(f):
 d=f.to_dict();assert all(i==0 for i,j in d);return fmpq_poly([d.get((0,j),fmpq(0)) for j in range(int(f.degrees()[1])+1)])
P0=spec(factors['IG'],fmpq(1),fmpq(1))
c0=spec(factors['cross'],fmpq(2),fmpq(1));m0=spec(factors['marker'],fmpq(1),fmpq(1,3));Hstar=univ(P0.resultant(c0,0)).gcd(univ(P0.resultant(m0,0)))
assert Hstar.degree()==190
T=fmpq_poly([0,1]);Hexp=T**48*(5*T-8)**2*(2*T-5)**2*(T-4)**2*(2*T*T-8*T+9)**2*(3*T*T-14*T+20)**2*(30*T**3-168*T*T+315*T-200)**2*(5*T**4-48*T**3+174*T*T-284*T+180)**2*(5*T*T-18*T+15)**4*(T-2)**10*(6*T**4-60*T**3+225*T*T-360*T+200)**24
assert Hstar==Hexp/Hexp.leading_coefficient()
for n,N,bound in [('cross',32,427),('marker',40,300)]:
 for i in range(1,N+2):
  vv=spec(factors[n],fmpq(i),fmpq(1)) if n=='cross' else spec(factors[n],fmpq(1),fmpq(i,1+i))
  assert vv.degrees()[0]==(11 if n=='cross' else 8)
  f=univ(P0.resultant(vv,0));assert f.degree()<=bound and (f%Hstar).is_zero()
 print(f"Universal {n} resultant: parameter degree bound {N}; {N+1} distinct exact evaluations preserve eliminated-variable degree, prove degree <= {bound} and division by the same monic degree-190 H.")
for p in (1321,10000019):
 assert s.isprime(p)
 cc=MC.get(('y','Y'),modulus=p);tt=Mod([0,1],p);zero0=Mod([0],p);one0=Mod([1],p);iv=lambda z:pow(int(z)%p,-1,p);cv=lambda q:int(q.numerator)*iv(q.denominator)%p
 Dfixed=132*tt**5-330*tt**4+300*tt**3-120*tt*tt+20*tt-1;nodes=[int(z) for z,m in Dfixed.roots() if m==1]
 assert Dfixed.degree()==5 and len(set(nodes))==5 and 0 not in nodes and 1 not in nodes
 hh=Mod([cv(a) for a in Hstar],p);assert hh.degree()==190
 def spec0(dd,r,w):
  o={}
  for (i,j,k,l),v in dd.items():o[(i,j)]=(o.get((i,j),0)+cv(v)*pow(r,k,p)*pow(w,l,p))%p
  return cc.from_dict(o)
 def univ0(f):
  d=f.to_dict();assert all(i==0 for i,j in d);return sum((int(v)*tt**j for (i,j),v in d.items()),zero0)
 p0=spec0(factors['IG'],1,1);count=0
 for w,z in permutations(nodes,2):
  r=z*iv(w)%p;p1=spec0(factors['cross'],r,w);p2=spec0(factors['marker'],r,w)
  assert (p0.degrees()[0],p1.degrees()[0],p2.degrees()[0])==(8,11,8)
  r1=univ0(p0.resultant(p1,0));r2=univ0(p0.resultant(p2,0))
  assert (r1.degree(),r2.degree())==(427,300) and r1%hh==zero0 and r2%hh==zero0
  a,b=r1//hh,r2//hh;assert (a.degree(),b.degree())==(237,110) and a.gcd(b)==one0
  count+=1
 assert count==20
 print(f"{p}: all 20 distinct fixed-node pairs attain full degree 237/110, with coprime quotient resultants. Remaining actual Y must be a root of H.")
from flint import fq_default_ctx as FC,fq_default_poly_ctx as PC,fmpz_mod_poly_ctx as MPC
sy0,sY0=s.symbols('y Y')
fs=[s.Poly(sum(s.Rational(str(c))*sY0**i for i,c in enumerate(q)),sY0,domain=s.QQ) for q,m in Hstar.factor()[1]]
counts=[];noreal=0;origin=0
for f in fs:
 if f.count_roots(-s.oo,s.oo)==0:noreal+=1;continue
 if f.eval(0)==0:origin+=1;continue
 root=s.RootOf(f.as_expr(),0);K=s.QQ if f.degree()==1 else s.QQ.algebraic_field(root)
 z=K.from_sympy(root)
 def coerce(poly):
  out={}
  for (i,j,r,w),q in poly.items():
   assert r==w==0
   a=K.convert(s.Rational(str(q)))*z**int(j)
   out[(int(i),)]=out.get((int(i),),K.zero)+a
  return s.Poly.from_dict(out,sy0,domain=K)
 a=coerce(factors['IG']);gg=s.Poly(sy0*(sy0-1)*(sy0-2)*(sy0-root),sy0,domain=K)
 for z0 in ratio_guards:
  for q in (z0.n,z0.d):
   g=coerce(q.to_dict());assert not g.is_zero
   gg*=g
 assert not a.is_zero
 while True:
  h=a.gcd(gg)
  if h.degree()==0:break
  a=a.exquo(h)
 counts.append((f.degree(),a.degree()))
 print(f"H factor {f.as_expr()}: exact guard-saturated first polynomial has y degree {a.degree()}.")
 if a.degree()==0:
  assert not a.is_zero;continue
 a=a.monic();coeff={}
 for (i,),l in a.rep.to_dict().items():
  coeff[int(i)]=[s.Rational(str(q)) for q in reversed(l.to_list())] if hasattr(l,'to_list') else [s.Rational(str(l))]
 for p in (1321,10000019):
  t=Mod([0,1],p);iv=lambda z:pow(int(z)%p,-1,p);cv=lambda q:int(s.numer(q))*iv(s.denom(q))%p
  Dfix=132*t**5-330*t**4+300*t**3-120*t*t+20*t-1;nodes=[int(z) for z,m in Dfix.roots() if m==1]
  assert Dfix.degree()==5 and len(set(nodes))==5 and 0 not in nodes and 1 not in nodes
  fp=Mod([cv(q) for q in f.all_coeffs()[::-1]],p);assert fp.degree()==f.degree()
  cnt=0
  for hf,m in fp.factor()[1]:
   F=FC(modulus=MPC(p)([int(hf[j]) for j in range(hf.degree()+1)]),var='Y');P=PC(F);alpha=F.gen()
   assert sum((F(int(hf[j]))*alpha**j for j in range(hf.degree()+1)),F(0)).is_zero()
   Ares=P([sum((F(cv(q))*alpha**j for j,q in enumerate(coeff.get(i,[]))),F(0)) for i in range(a.degree()+1)])
   assert Ares.degree()==a.degree() and Ares[Ares.degree()]==F(1)
   def reduce(dd,r,w):
    out=[F(0)]*(1+max(int(k[0]) for k in dd))
    for (i,j,k,l),q in dd.items():out[int(i)]+=F(int(q.numerator)*iv(q.denominator)*pow(r,int(k),p)*pow(w,int(l),p)%p)*alpha**int(j)
    return P(out)
   for w,z2 in permutations(nodes,2):
    r=z2*iv(w)%p;assert Ares.gcd(reduce(factors['cross'],r,w)).gcd(reduce(factors['marker'],r,w)).degree()==0
    cnt+=1
  assert cnt==20*len(fp.factor()[1])
  print(f"{p}: all {cnt} residue-field/fixed-pair assignments excluded; saturated monic degree retained.")
assert noreal==3 and origin==1 and sorted(counts)==[(1,4),(1,6),(1,7),(1,7),(2,6),(3,7),(4,0)]
print("Every real H factor accounted for with characteristic-zero guard saturation and exact good-place residue fields. Regular clean-repeat subchart is impossible; singular A or A0 and origin remain separate.")
