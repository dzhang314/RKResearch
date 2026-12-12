import sympy as sp
x,v,S=sp.symbols('x v S')
F=x*x*(2-x)
X=[1,2,2,S];V=[1,-4,0,S*S*(2-S)]
fp=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+sp.Rational(1,5)*(x-1)*v])
gg=lambda x,v:sp.Matrix([(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5])
M=sp.Matrix.hstack(*(fp(a,b)for a,b in zip(X,V)))
taps=M[:4,:].inv()*gg(x,v)[:4,:]
assert sp.cancel((M[4:,:]*taps-gg(x,v)[4:,:])[0]+(x-S)*(x-2)*(v-F)/5)==0
assert sp.cancel(taps[3].subs(v,F))==0
assert sp.cancel((sp.Matrix([[(a-1)*b for a,b in zip(X,V)]])*taps).subs(v,F)[0]-x*x*(x-1)*(3*x-7)/3)==0
x,v,S,R,e,h=sp.symbols('x v S R e h')
q=sp.Rational
harm=x*x*(2-x); wh=x*x*(x-1)*(3*x-7)/3; wv=(14-3*x*x-3*x)/12
W=sp.expand(wh+wv*(v-harm))
L0=x*(x-1)*(x-2)*(x*x-e*x+h)
basis=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v])
rhs=lambda x,v:sp.Matrix([(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5])
def fit(ffH,gamma):
 s=sp.rem(sp.expand(ffH-gamma*harm),L0,x)
 a5=q(5,4)*sp.Poly(s,x).nth(4)
 rr=sp.Poly(sp.expand(s-(x-2)*a5*harm/5),x)
 return sp.Matrix([[rr.nth(1),rr.nth(2),rr.nth(3),gamma-a5/5,a5]])
gh=-(x-1)*(3*x-7)/3-(x-1)*(x*x-e*x+h)/(3*(4-2*e+h))
VV=harm-4*(x-1)*(x*x-e*x+h)/(4-2*e+h)
assert sp.cancel(((x-2)*W-v*gh).subs(v,VV)+(VV-harm)*(VV+x*(3*x*x-15*x+20))/12)==0
Cs=[];fos=[];out=[]
for i,(fh,gm,sc,cL) in enumerate(zip((x**5,x*x*harm,wh),(0,4,q(-1,3)),(x**6/6,0,0),(-1,3,0))):
 co=fit(fh,gm)
 Adv=sp.expand((co*rhs(x,v))[0])
 C=sp.expand(Adv-sc-cL*W)
 assert sp.cancel(C.subs({x:2,v:0}))==0
 Cs.append(C);fos.append(co)
 # Find base cubic: at harmonic nodes 1,S,R except raw clock 2,
 # C(x,f)/f is polynomial (or a rational expression that can be divided).
 PH=sp.cancel(C.subs(v,harm)/harm)
 pol=sp.rem(sp.numer(PH),x**3-(e+1)*x*x+(h+e)*x-h,x)
 rem=sp.rem(sp.denom(PH),x**3-(e+1)*x*x+(h+e)*x-h,x)
 P2=sp.rem(pol*sp.invert(rem,x**3-(e+1)*x*x+(h+e)*x-h,x),x**3-(e+1)*x*x+(h+e)*x-h,x)
 val=sp.cancel(C.subs({x:2,v:-4})/-4)
 P3=sp.cancel(P2+(val-P2.subs(x,2))*(x-1)*(x*x-e*x+h)/(4-2*e+h))
 D=sp.factor(C-v*P3)
 out.append(D)

M=sp.Matrix.hstack(*(basis(a,b)for a,b in zip((1,2,2,S,R),(1,-4,0,harm.subs(x,S),harm.subs(x,R)))))
assert sp.cancel(M.det()+sp.Rational(32,5)*R*S*(R-2)*(R-1)*(R-S)*(S-2)*(S-1))==0
U=fit((x-1)*harm,1)
assert sp.cancel((U*rhs(x,v))[0]-W)==0
assert sp.cancel(((x-1)*v-(U*basis(x,v))[0])-sp.Rational(5,4)*(x-2)*(v-harm))==0
assert sp.cancel((out[0]+out[1]).subs(v,VV)+(VV-harm)*x*(x-2)**2/6)==0


a,b=sp.symbols('a b')
Dplus=out[0]+out[1]
K=(x-2)*W-v*gh
lsc=sp.cancel(Dplus.subs({x:a,v:0})/K.subs({x:a,v:0}))
l0c=sp.cancel(out[0].subs({x:a,v:0})/K.subs({x:a,v:0}))
lsr=sp.cancel(Dplus.subs(v,VV).subs(x,a)/K.subs(v,VV).subs(x,a))
l0r=sp.cancel(out[0].subs(v,VV).subs(x,a)/K.subs(v,VV).subs(x,a))

rw=VV.subs(x,a); dif=rw-harm.subs(x,a)
rrD=sp.cancel(out[0].subs({x:b,v:0})-l0c*K.subs({x:b,v:0}))
rpD=sp.cancel(Dplus.subs({x:b,v:0})-lsc*K.subs({x:b,v:0}))
d=sp.cancel(a-1-q(5,4)*lsc*(b-2))
def Eg(vv):
 return sp.cancel((x**5-(fos[0]*basis(x,v))[0])/((x-2)*(v-harm))-q(5,4)*(-1+l0c*(b-2))).subs({x:a,v:vv})
EC=sp.cancel(Eg(0));ER=sp.cancel(Eg(rw))
dl= -5*rw*(a-2)/(12*a*(a*a-6*a+10))
D=sp.cancel(d*dl*rrD-rpD*(dl*EC-q(5,4)*(a-b)*(ER-EC)))


PP=a*a-6*a+10
T0=3*a*a-15*a+20
DPr=sp.cancel(Dplus.subs(v,VV).subs(x,a)-lsc*K.subs(v,VV).subs(x,a))
assert sp.cancel(DPr-dif*rw*(a-2)**2/(6*T0))==0
assert sp.cancel(d.subs(b,a)-a*PP/(2*T0))==0
assert sp.cancel(4*a*(a-2)*(EC-(l0c/lsc)*d).subs(b,a)-(a*a*(e-2)-2*(a-1)*h))==0
assert sp.cancel(dl+q(5,4)*DPr/(d.subs(b,a)*(a-2)*dif))==0
Q10=lambda a,b:3*a**3*b*b-14*a**3*b+12*a**3-21*a*a*b*b+84*a*a*b-52*a*a+58*a*b*b-190*a*b+60*a-60*b*b+160*b
assert sp.cancel(D.subs(e,2+2*(a-1)*h/a**2)-5*b*b*(a-b)**2*(b-2)*(a**3*h+4*a**3-4*a*a*h-4*a*a+4*h)*Q10(a,b)/(96*a*a*PP*(3*a*a-15*a+20)))==0
assert sp.cancel((rw*h*(a-2)/a).subs(e,2+2*(a-1)*h/a**2)+(a**3*h+4*a**3-4*a*a*h-4*a*a+4*h))==0
E=lambda a,b:2*(a-1)*(3*a*a-15*a+20)-5*(a-2)**2*(b-2)
assert sp.cancel(E(a,b)-2*(3*a*a-15*a+20)*d)==0
assert sp.factor(Q10(a,a)-a*(a-2)*(3*a-11)*PP)==0
assert sp.expand(E(a,a)-a*PP)==0
assert sp.expand(Q10(a,0)-4*a*(3*a*a-13*a+15))==0
assert sp.expand(E(a,0)-2*a*(3*a*a-13*a+15))==0
print('paired original grade-six rank and safe projection factors: exact')
# Generic old marker divided by X(X-1)(X-2), then reduced through q.
x=sp.symbols('x');d0,d1,d2,d3=sp.symbols('d0 d1 d2 d3')
m=2*(a-1)/a**2; e=2+h*m
qq=x*x-e*x+h
P=sp.Poly(sp.rem(d0+d1*x+d2*x*x+d3*x**3,qq,x),x)
A,B=P.nth(0),P.nth(1)
I=sp.cancel(((e*m-1)*A+h*m*B+a*(-B-m*A))/(1-2*m))
assert sp.degree(sp.numer(I),h)<=1 and h not in sp.denom(I).free_symbols
print('paired raw marker is affine after multiplication by h: exact')


from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx
from flint import fq_default_ctx,fq_default_poly_ctx
from collections import Counter
ST=Counter(); BAD=[]
p=1697
Fp=fmpz_mod_poly_ctx(p);g5=Fp([-1,20,-120,300,-330,132])
labs=[int(x)for x,m in g5.roots()if m==1]
assert sorted(labs)==[216,337,849,1361,1482]
T=lambda a:3*a*a-15*a+20
def run(eta):
 C=fmpz_mod_mpoly_ctx.get(('t','a','b'),modulus=p)
 t,a,b=C.gens()
 div=lambda f,g:divmod(f,g)[0]if divmod(f,g)[1]==0 else None
 coeff=list(map(int,divmod(g5,Fp([-eta,1]))[0].coeffs()))
 P=lambda w:sum((v*w**j for j,v in enumerate(coeff)),C.constant(0))
 Q=3*a**3*b*b-14*a**3*b+12*a**3-21*a*a*b*b+84*a*a*b-52*a*a+58*a*b*b-190*a*b+60*a-60*b*b+160*b
 E=2*(a-1)*T(a)-5*(a-2)**2*(b-2)
 R=8*E*P(t*b)-T(a)*b*b*(2*(a-1)*T(b)-5*(b-2)**3)*P(2*t)
 K=div(8*P(t*a)-a*a*T(a)*P(2*t),a-2)
 RR=div(R,b-2); assert RR is not None
 F=div(Q.resultant(RR,'b'),a*(3*a*a-13*a+15)*(a*a-6*a+10)); assert F is not None

 G=div(K.resultant(F,'a'),t*t); assert G is not None and G.degrees()==(66,0,0)
 K2=K.compose(t,C.constant(2),b); K11=K.compose(t,C.constant(11*pow(3,-1,p)%p),b)
 uu=div(G,K2*K11);assert uu is not None and uu.degrees()==(58,0,0)
 pol0=lambda ff: Fp([int(ff.to_dict().get((i,0,0),0))for i in range(ff.degrees()[0]+1)])
 assert pol0(K2).gcd(pol0(K11)).degree()==0
 for a0 in [2,11*pow(3,-1,p)%p]:
  K0=K.compose(t,C.constant(a0),b)
  kk=Fp([int(K0.to_dict().get((i,0,0),0))for i in range(5)])
  assert kk.degree()==4 and kk.gcd(kk.derivative()).degree()==0
  for ff,m in kk.factor()[1]:
   W=fq_default_ctx(modulus=ff,var='j');Z=fq_default_poly_ctx(W);c=W.gen();z=Z.gen();A=W(a0)
   ev=lambda f0:Z([sum((W(int(v))*c**i for (i,l,k),v in f0.to_dict().items()if l==j),W(0))for j in range(f0.degrees()[1]+1)])
   Ea,Fb=ev(K),ev(F)
   g=Ea.gcd(Fb)
   if g.degree()!=1 or g(A)!=0 or Ea.degree()!=3:
    BAD.append((eta,a0,'exception a gcd',ff.degree(),g.degree()));continue
   ST['exception a',a0]+=ff.degree()
   if a0==2:continue
   evb=lambda f0:Z([sum((W(int(v))*c**i*A**j for (i,j,k),v in f0.to_dict().items()if k==l),W(0))for l in range(f0.degrees()[2]+1)])
   q=evb(Q); rr=evb(RR)
   g=q.gcd(rr)
   ST['exception b',q.degree(),rr.degree(),g.degree()]+=ff.degree()
   if q.degree()!=2 or g.degree()!=1 or g(A)!=0:BAD.append((eta,a0,'exception b gcd',ff.degree(),g.degree()))
 for fac,mul in pol0(uu).factor()[1]:
  assert mul==1
  K1=fq_default_ctx(modulus=fac,var='v'); Cp=fq_default_poly_ctx(K1); z=Cp.gen()
  x0=K1.gen()
  def eva(g):
   return Cp([sum((K1(int(v))*x0**i for (i,j0,k),v in g.to_dict().items()if j0==j),K1(0))for j in range(g.degrees()[1]+1)])
  U,V=eva(K),eva(F)
  w0=U.gcd(V)
  assert U.degree()==3 and w0.degree()==1
  a0=-w0[0]/w0[1]
  iv=lambda n:pow(int(n)%p,-1,p)
  pp=lambda v:sum((K1(c)*v**i for i,c in enumerate(coeff)),K1(0))
  FF=lambda v:v*(132*v**5-330*v**4+300*v**3-120*v*v+20*v-1)
  assert a0 not in [0,1,2] and x0!=0 and T(a0)!=0 and (a0*a0-6*a0+10)!=0 and pp(2*x0)!=0
  assert x0*a0!=K1(eta)
  m=2*(a0-1)/(a0*a0)
  th=K1(eta)/x0
  mu=-K1(3)*iv(2)*x0**2*pp(2*x0)
  ff1=FF(x0); ff2=-FF(2*x0)*iv(4)
  lin=(2-z)*ff1+(z-1)*ff2
  wh=z*z*(z-1)*(3*z-7)*iv(3)
  f=z*z*(2-z)
  g=-(FF(x0*z)-mu*(z-th)*wh-f*lin)
  div0=z*(z-1)*(z-2)
  DD,rem=divmod(g,div0);assert rem==0 and DD.degree()<=3
  def marker(h):
   e=2+h*m
   qa=z*z-e*z+h
   A,B=(DD%qa)[0],(DD%qa)[1]
   HMa=((e*m-1)*A+h*m*B+a0*(-B-m*A))/(1-2*m)
   exp=((2-a0)*ff1+(a0-1)*ff2)*h+(a0-1)*(a0-2)*HMa
   dh=-4*(a0-1)*qa(a0)/(1-2*m)
   return exp+mu*(a0-th)*(h*(14-3*a0*a0-3*a0)*iv(12)-5*dh*(a0-2)**2/(12*a0*(a0*a0-6*a0+10)))
  Lhead=marker(K1(2))-marker(K1(1))
  assert Lhead!=0 and marker(a0*a0)==0
  ST['ordinary marker']+=fac.degree()
for eta in labs:run(eta)

assert not BAD and dict(ST)=={('exception a',2):20,('exception a',1135):20,('exception b',2,4,1):20,'ordinary marker':290},(ST,BAD)
print('40 exceptional inlet roots force a=2 or b=a; 290 ordinary inlet roots give the sole marker solution h=a^2')