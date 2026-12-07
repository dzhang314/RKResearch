"""Both singular divisions, with exact field saturation and all residue places."""
import sympy as s
x,y,V,Y=s.symbols('x y V Y')
A=-36*x**3*y+72*x**3+24*x*x*y*y+84*x*x*y-264*x*x-72*x*y*y+32*x*y+240*x+32*y*y-80*y
C=9*x**3*y**4-36*x**3*y**3+36*x**3*y*y-6*x*x*y**5-15*x*x*y**4+130*x*x*y**3-148*x*x*y*y+24*x*y**5-50*x*y**4-84*x*y**3+160*x*y*y-24*y**5+92*y**4-80*y**3
res=s.factor(s.resultant(A,C,y));target=x**4*(x-3)*(x-2)**4*(3*x-5)**2*(3*x*x-15*x+20)*(9*x*x-46*x+60)*(9*x**3-39*x*x+50*x-12);assert s.Poly(res,x).monic()==s.Poly(target,x).monic()
records=[]
for f,m in s.factor_list(res)[1]:
 p=s.Poly(f,x,domain=s.QQ)
 if p.count_roots(-s.oo,s.oo)==0 or p.eval(0)==0 or p.eval(1)==0 or p.eval(2)==0:continue
 root=s.RootOf(f,0);K=s.QQ if p.degree()==1 else s.QQ.algebraic_field(root)
 aa=s.Poly(A.subs(x,root),y,domain=K);cc=s.Poly(C.subs(x,root),y,domain=K)
 g=aa.gcd(cc);gd=s.Poly(y*(y-1)*(y-2)*(y-root),y,domain=K)
 while True:
  div=g.gcd(gd)
  if div.degree()==0:break
  g=g.exquo(div)
 records.append((p.degree(),g.degree()))
 if f==x-3:assert g.monic().as_expr()==y-4
 else:assert g.degree()==0
assert sorted(records)==[(1,0),(1,1),(3,0)]
print('Vanishing rank slope: exact characteristic-zero resultant and field gcd saturation leave only x=3,y=4.')
X=s.symbols('X');B=X**2*(X-2)**2/4;J=5*s.integrate(B,X)/4;Q=X*(X-1)*(X-2)*(X-3);M=(X-4)*Q
IM=s.factor(s.integrate(M,X));assert s.expand(IM-X**2*(X-4)**2*(2*X*X-8*X+9)/12)==0 and s.discriminant(2*X*X-8*X+9,X)<0
uy=2*V;S=B.subs(X,4)-uy;ky=J.subs(X,4)-5*S/4;Qy=Q.subs(X,4)
dv=-V*(Qy+2*S)/B.subs(X,4);du=2*dv;dg=du;dk=5*(Qy+dg)/4
Gg=X*(-X+3)*(X-2)*(-4*V*X+4*V-4*X+16)/48
Gk=J-M/16+(ky-J.subs(X,4))*Q/Qy;G=dk*Gg-dg*Gk
assert s.factor(s.integrate(G,X).subs(X,4)-8*(7*V-8)/3)==0
assert s.factor(ky*du-uy*dk+2*V*(7*V-8)/3)==0
print('At the singular pair (3,4), real first nodal primitive gives Y=4; I_G=8(7V-8)/3 and Delta=-2V(7V-8)/3 contradict independence.')
# First primitive singularity: exact resultant before any divisions.
A0=15*y*Y*Y-60*y*Y+60*y-12*Y**3+45*Y*Y-40*Y
C0=-Y*(12*y*Y*Y-45*y*Y+40*y-10*Y**3+36*Y*Y-30*Y)
H4=6*Y**4-60*Y**3+225*Y*Y-360*Y+200
assert s.expand(s.resultant(A0,C0,y)-Y*Y*H4)==0
assert s.expand(A0.subs(Y,2))==4 and s.Poly(H4,Y).is_irreducible and s.Poly(H4,Y).count_roots(-s.oo,s.oo)==2
print('Vanishing first primitive slope gives the exact irreducible quartic H4 with two real roots, and y=(12Y^3-45Y^2+40Y)/(15(Y-2)^2).')

# Actual rational construction on the quartic first-primitive singularity.
from flint import fmpq_mpoly_ctx as Ctx,fmpq_mpoly as Poly,fmpq
ctx=Ctx.get(('x','Y','R','W'));xp,Yp,Rp,Wp=ctx.gens();one=ctx.constant(1);zero=ctx.constant(0)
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
Y,x,R,W=map(Rat,(Yp,xp,Rp,Wp))
# x from first nodal primitive, then V from affine rank equation.
y=(12*Y**3-45*Y**2+40*Y)/(15*(Y-2)**2)
A0=Rat(1)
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
assert I(M,Y).n is not None
IG=I(G,Y)
# preserve all factors for later audit
cr=ev(M,Y)*I(G,R*Y)-ev(G,Y)*I(M,R*Y)
F=lambda z:z*(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1)
s0=W/Y;de=F(2*s0)/J(Rat(2));dx=F(x*s0)/J(x);dm=de+(y-2)*(dx-de)/(x-2)
marker=du*F(y*s0)-dm*(ky*du-uy*dk)
Delta=ky*du-uy*dk
ratio_guards=[x,y,V,A,Delta,S,x-1,x-2,x-y]
# Full characteristic-zero quartic field, then genuine good reductions.
X0,Y0=s.symbols('x Y');f=s.Poly(6*Y0**4-60*Y0**3+225*Y0**2-360*Y0+200,Y0,domain=s.QQ)
root=s.RootOf(f.as_expr(),0);K=s.QQ.algebraic_field(root);z=K.from_sympy(root)
def coerce(poly):
 out={}
 for (i,j,r,w),q in poly.items():
  assert r==w==0
  a=K.convert(s.Rational(str(q)))*z**int(j)
  out[(int(i),)]=out.get((int(i),),K.zero)+a
 return s.Poly.from_dict(out,X0,domain=K)
a=coerce(IG.n.to_dict());gd=s.Poly(X0*(X0-1)*(X0-2),X0,domain=K)
assert a.degree()==7
for u in ratio_guards:
 for g in (u.n,u.d):
  g0=coerce(g.to_dict());assert not g0.is_zero
  gd*=g0
while True:
 h=a.gcd(gd)
 if h.degree()==0:break
 a=a.exquo(h)
a=a.monic();assert a.degree()==6
print('Exact quartic field guard saturation: raw first-primitive numerator degree7 gives a monic x candidate of degree6.')
coeff={int(i):[s.Rational(str(q)) for q in reversed(l.to_list())] for (i,),l in a.rep.to_dict().items()}
cp=cr.n.to_dict();mp=marker.n.to_dict()
from flint import nmod_poly as Mod,fq_default_ctx as FC,fq_default_poly_ctx as PC,fmpz_mod_poly_ctx as MPC
from itertools import permutations
for p in (1321,10000019):
 assert s.isprime(p)
 t=Mod([0,1],p);iv=lambda z:pow(int(z)%p,-1,p);cv=lambda q:int(s.numer(q))*iv(s.denom(q))%p
 fixed=132*t**5-330*t**4+300*t**3-120*t*t+20*t-1;nodes=[int(z) for z,m in fixed.roots() if m==1]
 assert fixed.degree()==5 and len(set(nodes))==5 and 0 not in nodes and 1 not in nodes
 fp=Mod([cv(q) for q in f.all_coeffs()[::-1]],p);assert fp.degree()==4
 cnt=0
 for h,m in fp.factor()[1]:
  F=FC(modulus=MPC(p)([int(h[j]) for j in range(h.degree()+1)]),var='Y');P=PC(F);alpha=F.gen()
  assert sum((F(int(h[j]))*alpha**j for j in range(h.degree()+1)),F(0)).is_zero()
  Ares=P([sum((F(cv(q))*alpha**j for j,q in enumerate(coeff.get(i,[]))),F(0)) for i in range(7)])
  assert Ares.degree()==6 and Ares[6]==F(1)
  def reduce(dd,r,w):
   out=[F(0)]*(1+max(int(k[0]) for k in dd))
   for (i,j,k,l),q in dd.items():out[int(i)]+=F(int(q.numerator)*iv(q.denominator)*pow(r,int(k),p)*pow(w,int(l),p)%p)*alpha**int(j)
   return P(out)
  for w,z2 in permutations(nodes,2):
   r=z2*iv(w)%p;assert Ares.gcd(reduce(cp,r,w)).gcd(reduce(mp,r,w)).degree()==0
   cnt+=1
 assert cnt==(40 if p==1321 else 20)
 print(f"{p}: all {cnt} quartic residue-field/fixed-pair assignments excluded, full monic degree6 retained and raw cross/marker gcd one.")
print('Both singular cases excluded exactly; together with regular and earlier packets, no nonzero fourth label remains.')
