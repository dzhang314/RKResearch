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


a,b,z=sp.symbols('a b z'); T=lambda x:3*x*x-15*x+20
bb=(8*a-20)/(3*a-8)
m=(3*a*a-6*a-4)/(4*a*(2*a-5))
ellp=2*(a-2)**2/T(a)
K=(x-2)*W-v*gh
l0=sp.cancel(out[0].subs({x:a,v:0})/K.subs({x:a,v:0}))
D0=sp.cancel(out[0].subs({x:z,v:0})-l0*K.subs({x:z,v:0}))
DP=sp.cancel((out[0]+out[1]).subs({x:z,v:0})-ellp*K.subs({x:z,v:0}))
F0=sp.cancel((x**5-(fos[0]*basis(x,v))[0]-(-1+l0*(z-2))*q(5,4)*(x-2)*(v-harm))/((x-2)*(v-harm)))
F0=sp.cancel(F0.subs(v,0))
ep=lambda t:t-1-q(5,4)*ellp*(z-2)
ss=lambda t:q(5,4)*(t-z)
D=sp.cancel(D0*(ep(a)*ss(b)-ep(b)*ss(a))+DP*(ss(a)*F0.subs(x,b)-ss(b)*F0.subs(x,a)))

D=sp.factor(D.subs({b:bb,e:2+h*m}))
s0=a+bb
Q10=(s0-8)*z*z+(s0+10)*z-8*s0+20
want=5*h*z*z*(z-a)*(a-2)*(3*a-10)*(z-2)*(3*a*z-8*a-8*z+20)*Q10/(384*a*(2*a-5)*T(a))
assert sp.cancel(D-want)==0
# Recover actual stage-ten W with the original two donor corrections.
d0=sp.cancel(ep(z))
assert sp.cancel(d0-((s0-10)*z+4*s0-10)/(6*(s0-5)))==0
wactual=sp.cancel(W.subs({x:z,v:0})-q(5,4)*DP/d0)
assert sp.cancel(wactual+z**4*(s0-5)*(z*z-6*z+10)/(4*((s0-10)*z+4*s0-10)))==0
print('actual clean-tenth rank determinant and W reconstruction: exact')


X,t,s,eta=sp.symbols('X t s eta')
d=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
p=sp.div(d,X-eta,X)[0]
a=8*p.subs(X,t*X)-p.subs(X,2*t)*X**2*(3*X**2-15*X+20)
assert sp.rem(a,X-2,X)==0
q=sp.div(a,X-2,X)[0]
Y=X**2-s*X+(8*s-20)/3
R=sp.rem(q,Y,X)
rr=sp.Poly(R,X)
assert all(sp.degree(v,t)<=4 and sp.degree(v,s)<=2 for v in rr.all_coeffs())
LL=sp.resultant(rr.nth(0),rr.nth(1),s)
q7=sp.cancel(LL/(t*sp.Poly(q,X).nth(3)**2))
assert sp.denom(q7).free_symbols.isdisjoint({t,eta}) and sp.degree(q7,t)==7
print('exact characteristic-zero inlet resultant t times cubic leader squared times degree seven')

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
  assert all(Q.degree()==2 for Q in Rs)
  if g.degree()!=1:
   bad.append((eta,'s gcd degree',ff.degree(),g.degree()));continue
  si=-g[0]/g[1]
  Pa=lambda z:sum((K(int(a))*z**j for (j,k,l),a in pp1.to_dict().items()),K(0))
  if ti==0 or Pa(2*ti)==0 or si in [4,5,8] or 3*si-20==0:
   bad.append((eta,'guard',ff.degree(),str(si),str(ti)));continue
  q10=(si-8)*z*z+(si+10)*z-8*si+20
  mark=3*z**3*(si-5)*(z*z-6*z+10)*Pa(2*ti)-8*((si-10)*z+4*si-10)*Pa(ti*z)
  g10=q10.gcd(mark)
  stats[('t case',g10.degree())]+=ff.degree()
  if g10.degree()!=0:bad.append((eta,'z gcd',ff.degree(),str(g10)))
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

assert not bad and dict(stats)=={'deg4 gcd':5,('t case',0):35,'Cauchy ready':35},(stats,bad)
print('5 fixed shared hosts: degree-drop cases excluded; all 35 reconstructed t,s residues fail clean10')
print('35 Cauchy two-by-two systems fix the final pair of early clean labels in the remaining raw10 branch')
