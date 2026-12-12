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


y=sp.symbols('y')
q2=sp.symbols('q2')
Ta=lambda a:3*a*a-15*a+20
Vb=sp.factor(b*((b-2)**2*Ta(a)/(a-2)**2-Ta(b)))
db=sp.factor(Vb-harm.subs(x,b))
La=sp.factor((db+2*b*(b-1))/(2*(b-1)*(b-2)))
hh=2*b+La*q2;ee=2+(hh-q2)/2
rep={e:ee,h:hh}
fo=sp.factor(sp.cancel((l0c-l0r.subs(a,b)).subs(rep,simultaneous=True)))
A0=(a-3)*(a-4)*b*b+(a*a+4*a-20)*b-8*(a*a-3*a+1)
Qr=-4*(a-2)**2*(b-1)*(b-2)/A0
expected=3*(a-b)*(A0*q2+4*(a-2)**2*(b-1)*(b-2))/(4*a*(b-2)*(b-1)*Ta(a))
assert sp.cancel(fo-expected)==0
assert sp.cancel(hh.subs(q2,Qr)+4*a*b*(a-2)*(b-1)/A0)==0
assert sp.cancel(Vb-b*(a-b)*(3*a*b-8*a-8*b+20)/(a-2)**2)==0
print('distinct mixed pair: old harmonic sum and product are rationally fixed by the two clocks',flush=True)
assert sp.cancel(fo.subs(q2,Qr))==0
erp=sp.factor(ee.subs(q2,Qr));hrp=sp.factor(hh.subs(q2,Qr))
sub={e:erp,h:hrp}
D0=sp.factor((out[0].subs({x:y,v:0})-l0c*K.subs({x:y,v:0})).subs(sub,simultaneous=True))
DP=sp.factor(Dplus.subs({x:y,v:0})-lsc*K.subs({x:y,v:0}))
E0=(x**5-(fos[0]*basis(x,v))[0])/((x-2)*(v-harm))+q(5,4)*(1-l0c*(y-2))
Ea=sp.factor(E0.subs({x:a,v:0}).subs(sub,simultaneous=True))
Eb=sp.factor(E0.subs({x:b,v:Vb}).subs(sub,simultaneous=True))
Phead=y-1-q(5,4)*lsc*(y-2)
rawdet=sp.factor((b-a)*D0*Phead-DP*((b-y)*Ea+(y-a)*Eb))
Pn=sp.factor_list(sp.numer(rawdet),a,b,y)[1]
PP=next(f for f,m in Pn if sp.degree(f,b)==1 and sp.degree(f,y)==3)
ratio=sp.cancel(rawdet*Ta(a)*A0/(PP*y*y*(y-a)*(a-b)*(b-1)*(y-2)))
assert ratio.is_Rational and ratio!=0
PB=sp.Poly(PP,b).nth(1); PC=sp.Poly(PP,b).nth(0)
assert sp.degree(PB,y)==sp.degree(PC,y)==3
N10=(a*a-10*a+20)*y+4*a*a-10*a
assert sp.cancel(Phead-N10/(2*Ta(a)))==0
W10=sp.factor(W.subs({x:y,v:0})-q(5,4)*DP/Phead)
assert sp.cancel(W10+y**4*Ta(a)*(y*y-6*y+10)/(12*N10))==0
print('clean tenth: the original driver is rational in its clock and the grade constraint is linear in the raw clock',flush=True)


Rdiag=sp.factor(sp.resultant(PB,PC,y))
fa=3*a*a-16*a+22;fb=5*a*a-28*a+40
Qdiag=a*a*(a-2)**7*(2*a-5)**2*(3*a-7)*fa*Ta(a)*fb
c0=sp.cancel(Rdiag/Qdiag)
assert c0.is_Rational and c0!=0
assert all(sp.discriminant(f,a)<0 for f in (fa,Ta(a),fb))
for av,g in ((q(5,2),y),(q(7,3),y-1)):
 assert sp.Poly(sp.gcd(PC.subs(a,av),PB.subs(a,av)),y).monic().as_expr()==g
from math import isqrt
assert all(isqrt(v)**2!=v for v in (990**2-4*179685,179685))
from flint import fmpz_mod_poly_ctx
p=1697;F=fmpz_mod_poly_ctx(p);t=F.gen()
aa=7*pow(3,-1,p)%p
BB=(aa*aa-10*aa+20)+4*aa*aa-10*aa
Taa=3*aa*aa-15*aa+20
for eta in (849,216):
 P0=F([-1,20,-120,300,-330,132])
 P,res=divmod(P0,t-eta);assert res==0
 alpha=(66*eta-33)%p
 assert eta==pow(2,-1,p) or ((alpha**4-990*alpha*alpha+179685)%p==0 and (4*alpha**3-1980*alpha)%p!=0)
 K=8*P(aa*t)-aa*aa*Taa*P(2*t)
 L=8*BB*P(t)-5*Taa*P(2*t)
 assert K.degree()==L.degree()==4 and K.gcd(L).degree()==0
 print('host residue',eta,': only new simultaneous slope degeneracy (a,y)=(7/3,1) is impossible',flush=True)
