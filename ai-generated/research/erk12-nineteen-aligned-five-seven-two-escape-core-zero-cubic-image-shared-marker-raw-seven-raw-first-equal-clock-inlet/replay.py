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


Ta=3*a*a-15*a+20;va=VV.subs(x,a)
d_a=va-harm.subs(x,a)
cPa=sp.cancel((lsc-lsr)*K.subs({x:a,v:0}))
c0a=sp.cancel((l0c-l0r)*K.subs({x:a,v:0}))
cca=lambda f:sp.cancel(f.subs({x:a,v:va}))
u0a=q(5,4)*(a-2)*d_a
ca0=sp.cancel(cca(x**5-(fos[0]*basis(x,v))[0])-(-1+l0r*(a-2))*u0a)
cap=sp.cancel(cca(x**5+x*x*v-((fos[0]+fos[1])*basis(x,v))[0])-(2+lsr*(a-2))*u0a)
assert sp.cancel(cap-(a-2)*d_a*(a-1-q(5,4)*lsr*(a-2)))==0
d=sp.cancel(cPa*ca0-c0a*cap)

q2=4-2*e+h
F2=va*q2+a*a*(e-2)-2*(a-1)*h
assert sp.cancel(d+a*a*(a-2)**3*d_a*va*F2/(24*(va+a*Ta)))==0
assert sp.cancel(cPa+a**3*(a-2)**3*va/(6*(va+a*Ta)))==0
print('raw-first equal-clock calibrated grade equations: exact guarded determinant',flush=True)
B0=2*(a-1)*va+a*a*(a*a-6*a+10)
assert sp.cancel(cap-((a-2)*d_a*B0/(2*(va+a*Ta))))==0
W9=-a**4*(a*a-6*a+10)*(va+a*Ta)/(12*B0)
assert sp.cancel(W.subs({x:a,v:0})-cPa*u0a/cap-W9)==0
V0,pv,qv=sp.symbols('V0 pv qv')
F2new=V0*qv+a*a*(e-2)-2*(a-1)*h
Hr=(a*a-2*V0)*qv/(a-2)**2
Er=2+(Hr-qv)/2
assert sp.cancel(F2new.subs({e:Er,h:Hr},simultaneous=True))==0
rr=sp.expand(V0*qv-harm.subs(x,a)*qv+4*(a-1)*(a*a-a*Er+Hr))
df=(5*a-6)*V0+a*a*(a-2)**2-4*a*(a-1)
assert sp.cancel((a-2)*rr-qv*df-4*a*(a-1)*(a-2)**2)==0
PP=a*a-6*a+10
b1=16*(a-1)*pv-a**3*PP
b0=a*a*PP*(8*pv-a*a*Ta)
rx=sp.factor(sp.resultant(b1,b0,pv))
assert sp.cancel(rx+40*a**4*(a-2)**3*PP)==0
print('actual clean marker determines the raw amplitude without rank loss',flush=True)
print('both harmonic invariants are determined without division by 5a-6',flush=True)
