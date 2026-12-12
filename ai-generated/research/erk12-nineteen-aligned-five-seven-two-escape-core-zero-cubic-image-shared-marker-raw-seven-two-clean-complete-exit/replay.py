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


z,s,w=sp.symbols('z s w')
cc=(8*s-20)/3
ee=2+h*(s-2)/cc
ell=2*(s-4)/(3*(s-5))
ell0=ell*(1-3*h/(2*cc))
WW=w*w*(2-w)
co0=fos[0]
E0=sp.cancel((w**5-(co0*basis(w,0))[0])/((w-2)*(-WW))-q(5,4)*(-1+ell0*(z-2)))
E0=sp.cancel(E0.subs(e,ee))
B=w*w-s*w+cc
P=sp.Poly(sp.rem(sp.numer(E0)*sp.invert(sp.denom(E0),B,w),B,w),w)

tt=P.as_expr()
std=-(9*h*s**2+36*h*s*w-45*h*s*z-9*h*s-180*h*w+180*h*z-90*h-96*s*s*w+80*s*s*z-64*s*s+720*s*w-520*s*z+320*s-1200*w+800*z-400)/(48*(s-5)*(2*s-5))
assert sp.cancel(tt-std)==0
assert sp.cancel(tt.subs(h,0)-(w-1-q(5,4)*ell*(z-2)))==0
D0clean=sp.cancel(out[0].subs({x:z,v:0,e:ee})-ell0*(z-2)*W.subs({x:z,v:0}))
Dplusclean=sp.cancel((out[0]+out[1]).subs({x:z,v:0,e:ee})-ell*(z-2)*W.subs({x:z,v:0}))
assert sp.cancel((D0clean-Dplusclean).subs(h,0))==0


# y is the clean receiver above named z; w is the raw donor variable.
ER=sp.cancel((w**5-(co0*basis(w,VV.subs(x,w)))[0])/((w-2)*(VV.subs(x,w)-w*w*(2-w)))-q(5,4)*(-1+ell0*(z-2)))
ER=sp.factor(ER.subs(e,ee)-P.as_expr())

U= -2*s*s*w*w-7*s*s*w+40*s*s+s*w**3+41*s*w*w-80*s*w-180*s-16*w**3-42*w*w+240*w+200
Vconst=-8*w*(2*w-s)*(2*s-5)*(w-1)
hs=sp.factor(-Vconst/U)
g=sp.cancel(VV.subs(x,w).subs(e,ee))
d=sp.factor((g-w*w*(2-w)).subs(h,hs))

Rp=sp.factor(-w*(w-2)**2/6+ell*(g+w*(3*w*w-15*w+20))/12)
Dtap=w-1-q(5,4)*ell*(w-2)
delta=sp.factor((-q(5,4)*Rp/((w-2)*Dtap)).subs(h,hs))

Bh=3*s*w-8*s-3*w*w+20
assert sp.cancel(delta-5*Bh/(12*(s-2*w)))==0
assert sp.cancel(ER.subs(h,hs)-(w-1)*((s-12)*w+5*s-10)*Bh/U)==0
assert sp.cancel(g.subs(h,hs)+Bh*(s*w*w+s*w-8*s-8*w*w+10*w+20)/((s-4)*(s-2*w)))==0
R0=-(w-2)*(-3*ee*w+3*h+2*w*w+2*w)/12+ell0*(g+w*(3*w*w-15*w+20))/12
P0=sp.cancel(P.nth(0).subs(z,w)); P1=P.nth(1)
S1=-1-q(5,4)*ell*(w-2)
Dd=sp.factor(sp.Matrix([[Rp,S1,1],[0,-q(5,4)*w,q(5,4)],[R0,P0,P1]]).det())
assert sp.cancel(Dd+5*(w-2)*(h*U+Vconst)/(384*(s-5)*(2*s-5)))==0
# Predicted sum of normalized donor taps satisfies both actual rows
# as a rational identity, including the canceled rank point.
SS=q(4,5)*delta*(w-2)
assert sp.cancel(Rp.subs(h,hs)+Dtap*SS)==0
assert sp.cancel(R0.subs(h,hs)+(P0+P1*w).subs(h,hs)*SS)==0
print('symmetric raw10 determinant, reconstructed V,W and clean11 affine-span identities: exact')


from itertools import permutations
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_mpoly_ctx
from collections import Counter
p=1697
Fp=fmpz_mod_poly_ctx(p); X=Fp.gen()
D=Fp([-1,20,-120,300,-330,132])
labs=sorted(int(a)for a,m in D.roots()if m==1);assert labs==[216,337,849,1361,1482]
iv=lambda a:pow(int(a)%p,-1,p)
stats=Counter();bad=[]
for eta in labs:
 C=fmpz_mod_mpoly_ctx.get(('x','t','s'),modulus=p);x,t,s=C.gens()
 div=lambda a,b:divmod(a,b)[0]if divmod(a,b)[1]==0 else (_ for _ in ()).throw(Exception('division'))
 pp1=div(D[5]*x**5+int(D[4])*x**4+int(D[3])*x**3+int(D[2])*x*x+int(D[1])*x+int(D[0]),x-eta)
 pp=lambda v:pp1.compose(v,t,s)
 B=div(8*pp(t*x)-pp(2*t)*x*x*(3*x*x-15*x+20),x-2)
 dd=B.to_dict()
 f=lambda j:sum((int(c)*t**k for (l,k,m),c in dd.items()if l==j),C.constant(0))
 F4=f(3)
 cv=lambda f0:Fp([int(f0.to_dict().get((0,j,0),0))for j in range(f0.degrees()[1]+1)])
 assert F4.degrees()[1]==4
 g4=cv(F4).gcd(cv(3*f(0)+8*f(1)+20*f(2)))
 stats['deg4 gcd' if g4.degree()==0 else 'bad deg4 gcd']+=1
 m=(8*s-20)*iv(3)
 R0=f(0)-m*f(2)-m*s*f(3)
 R1=f(1)+s*f(2)+(s*s-m)*f(3)
 P=R0.resultant(R1,'s')
 Q7=cv(div(P,t*F4**2))
 assert Q7.degree()==7
 if Q7.gcd(Q7.derivative()).degree()!=0:
  bad.append((eta,'multiple t'));continue
 for ff,n in Q7.factor()[1]:
  K=fq_default_ctx(modulus=ff,var='v'); ti=K.gen()
  sr=fq_default_poly_ctx(K); z=sr.gen()
  Rs=[sr([sum((K(int(a))*ti**k for (l,k,m),a in f0.to_dict().items()if m==j),K(0))for j in range(3)])for f0 in (R0,R1)]
  g=Rs[0].gcd(Rs[1])
  if g.degree()!=1:
   bad.append((eta,'s gcd degree',ff.degree(),g.degree()));continue
  si=-g[0]/g[1]
  Pa=lambda z:sum((K(int(a))*z**j for (j,k,l),a in pp1.to_dict().items()),K(0))
  if ti==0 or Pa(2*ti)==0 or si in [4,5,8] or 3*si-20==0:
   bad.append((eta,'guard',ff.degree(),str(si),str(ti)));continue
  PR=K(1-eta)
  FF=lambda y:y*(132*y**5-330*y**4+300*y**3-120*y*y+20*y-1)
  Fref=FF(1-z); F0=Fref//(z-PR)
  assert Fref%(z-PR)==0
  Lub=sum((Fref[i]*sum((z**(i-j-1)*iv(j+1)for j in range(i)),sr([]))for i in range(1,7)),sr([]))-(Fref-K(1))//z*iv(42)
  epair=(z-1)**2+ti*si*(z-1)+ti**2*(8*si-20)*iv(3)
  E4=(z-1)*(z-1+2*ti)*epair
  P0=z*z*(z-PR)*Lub*E4%F0
  P1=z*P0%F0; P2=z*z*P0%F0
  dd=P0[3]*P1[4]-P0[4]*P1[3]
  if dd==0:bad.append((eta,'Cauchy determinant',ff.degree()));continue
  u=(P0[3]*P2[4]-P0[4]*P2[3])/dd
  v=(P1[3]*P2[4]-P1[4]*P2[3])/dd
  U=z*z-u*z+v
  if U.gcd(U.derivative()).degree()!=0 or U.gcd(E4*(z-PR)).degree()!=0:
   bad.append((eta,'Cauchy distinctness',ff.degree(),str(U.gcd(E4*(z-PR)))));continue
  assert (P2-u*P1+v*P0)[3]==0 and (P2-u*P1+v*P0)[4]==0
  stats['Cauchy ready']+=ff.degree()

  # Raw stage 10 and true clean stage 11.
  ww=z; ss=si
  c=(8*ss-20)*iv(3); m=(ss-2)/c
  ep=2*(ss-4)/(3*(ss-5))
  U0=(ss-16)*ww**3+(-2*ss**2+41*ss-42)*ww**2+(-7*ss**2-80*ss+240)*ww+40*ss**2-180*ss+200
  HN=8*ww*(2*ww-ss)*(2*ss-5)*(ww-1)
  Cr=3*(ss-2*ww)*(ww-1)*((ss-12)*ww+5*ss-10)
  qb=ww*ww-ss*ww+c
  rank0=lambda x:x-1-K(5)*iv(4)*ep*(x-2)
  if U0.gcd(HN).degree()!=0 or ss in [10,16] or 2*ss-5==0:
   bad.append((eta,'raw10 U/HN or s leading',ff.degree()));continue
  # F0 at any clean receiver and the affine extension of its two donor reads.
  W0=lambda y:-y**3*(3*y*y-15*y+20)*iv(12)
  Vh=lambda y:y*y*(2-y)
  dp0=lambda y:-y**3*(y-2)**3*iv(6)-ep*(y-2)*W0(y)
  def J(y,h):
   e=2+m*h
   lp=ep*(1-3*h/(2*c))
   d0=-h*y*y+(3*e+3*h+3)*y**3*iv(3)+(-4*e-h-5)*y**4*iv(4)+(5*e+15)*y**5*iv(20)-y**6*iv(6)-(-1+lp*(y-2))*W0(y)
   den=48*(ss-5)*(2*ss-5)
   p0=-(9*h*ss**2-45*h*ss*y-9*h*ss+180*h*y-90*h+80*ss**2*y-64*ss**2-520*ss*y+320*ss+800*y-400)/den
   p1=-(36*h*ss-180*h-96*ss**2+720*ss-1200)/den
   return d0,p0,p1
  # Exceptional clean-donor rank at raw10: when F+ is collinear
  # with F*, check F0 restores full rank through the same actual taps.
  r10=-(4*ss-10)/(ss-10)
  if U0(r10)==0 or HN(r10)==0 or r10 in [0,1,2,ss*iv(2)]:
   bad.append((eta,'exceptional raw10 rank denom',ff.degree(),str(r10)));continue
  h10=HN(r10)/U0(r10)
  _,p0,p1=J(r10,h10)
  if p0+p1*r10==0:
   bad.append((eta,'exceptional raw10 rank',ff.degree()));continue
  normalized11=(1-ti*ww)**2-u*(1-ti*ww)+v
  normalized11/=ti**2
  sy=(2-u)/ti; py=(1-u+v)/(ti*ti)
  wmark=lambda y:-K(2)*iv(3)*y*Pa(ti*y)/Pa(2*ti)
  Sp=K(4)*iv(5)*(wmark(ww)-W0(ww))
  Sx=(1+K(5)*iv(4)*ep*(ww-2))*Sp-dp0(ww)
  def jj(h):
   dr,p0,p1=J(ww,h)
   return dr+p0*Sp+p1*Sx
  J0=jj(K(0))%normalized11
  assert jj(K(0))==0 and J0==0
  J1=jj(K(1))%normalized11
  G1=(Sx-ww*Sp)%normalized11
  C0=8*(2*ss-5)*ww*J1[0]+3*((ss-12)*ww+5*ss-10)*G1[0]
  C1=8*(2*ss-5)*ww*J1[1]+3*((ss-12)*ww+5*ss-10)*G1[1]
  cnd=C0*C0+sy*C0*C1+py*C1*C1
  if cnd.degree()!=2:bad.append((eta,'candidate degree',ff.degree(),cnd.degree()));continue
  # Polynomial rational functions in the prospective last raw clock.
  one=sr([K(1)])
  class R:
   def __init__(self,a,b=None):
    self.a=a if isinstance(a,type(one)) else sr([a])
    self.b=one if b is None else b if isinstance(b,type(one)) else sr([b])
    assert self.b!=0
    if self.a==0:self.b=one
    else:
     g=self.a.gcd(self.b)
     self.a=self.a//g;self.b=self.b//g
   def __add__(f,g):
    g=g if isinstance(g,R)else R(g)
    return R(f.a*g.b+g.a*f.b,f.b*g.b)
   __radd__=__add__
   def __neg__(f):return R(-f.a,f.b)
   def __sub__(f,g):return f+-g if isinstance(g,R)else f+R(-g)
   def __rsub__(f,g):return -f+g
   def __mul__(f,g):
    g=g if isinstance(g,R)else R(g)
    return R(f.a*g.a,f.b*g.b)
   __rmul__=__mul__
   def __truediv__(f,g):
    g=g if isinstance(g,R)else R(g)
    return R(f.a*g.b,f.b*g.a)
  hr=R(HN,U0); er=2+hr*m; qr2=4-2*er+hr
  zR=R(ww)
  Fz=FF(ti*ww)
  theta=K(eta)/ti
  mu=-K(3)*iv(2)*ti*ti*Pa(2*ti)
  Vz=R(Vh(ww))-(zR-1)*4*(zR*zR-er*zR+hr)/qr2
  Delta=R(5*(3*ss*ww-8*ss-3*ww**2+20),12*(ss-2*ww))
  Wz=R(W0(ww))+Vz*((14-3*ww*ww-3*ww)*iv(12))+Delta*(zR-2)*(Vz-R(Vh(ww)))
  # Old harmonic marker interpolation at the two roots of q.
  A0=FF(ti); A2=-FF(2*ti)*iv(4)
  pol=FF(ti*ww)-mu*(ww-theta)*(ww*ww*(ww-1)*(3*ww-7)*iv(3))-Vh(ww)*((2-ww)*A0+(ww-1)*A2)
  assert pol%(ww*(ww-1))==0
  small=-(pol//(ww*(ww-1)))
  def remp(f):
   a,b=R(0),R(0)
   for j in range(f.degree(),-1,-1):
    a,b=R(f[j])-hr*b,a+er*b
   return a,b
  A,B=remp(small); g0,g1=remp(ww*(ww-2)**2)
  dd0=g0*(g0+er*g1)+hr*g1*g1
  ff0=(A*(g0+er*g1)+hr*g1*B)/dd0
  ff1=(g0*B-g1*A)/dd0
  Ma=R((2-ww)*A0+(ww-1)*A2)+(zR-1)*(zR-2)*(ff0+ff1*zR)
  mr=R(Fz)-Vz*Ma-Wz*(mu*(ww-theta))
  qr1=1-er+hr
  guards=U0*HN*(ss-2*ww)*qr1.a*qr2.a*mr.b
  cbad=cnd.gcd(guards)
  if cbad.degree()!=0:
   bad.append((eta,'candidate guards',ff.degree(),str(cbad)));continue
  cg=cnd.gcd(mr.a)
  if cg.degree()!=0:bad.append((eta,'actual raw marker',ff.degree(),str(cg)))
  stats[('stage11 candidate',cg.degree())]+=ff.degree()

assert not bad and dict(stats)=={'Cauchy ready':35,('stage11 candidate',0):35,'deg4 gcd':5},(stats,bad)
print('35 exceptional rank denominators verified; all distinct-raw quadratic projections coprime to the original marker')
