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
K=(x-2)*W-v*gh
Dplus=out[0]+out[1]; Dstar=q(3,2)*Dplus+out[2]
assert sp.cancel(Dstar-K)==0
fst=q(3,2)*(x**5+x*x*v)+W;co=q(3,2)*(fos[0]+fos[1])+fos[2]
assert sp.cancel(fst-(co*basis(x,v))[0]-(b+1)*((x-1)*v-(U*basis(x,v))[0])-q(5,4)*(x-b)*(x-2)*(v-harm))==0
slope=sp.cancel(Dplus.subs({x:a,v:0})/K.subs({x:a,v:0}))
assert sp.cancel(slope-2*(a-2)**2/(3*a*a-15*a+20))==0
rr=sp.cancel(Dplus.subs({x:b,v:0})-slope*K.subs({x:b,v:0}))
assert sp.cancel(rr+b**3*(a-b)*(b-2)*(3*a*b-8*a-8*b+20)/(6*(3*a*a-15*a+20)))==0
Aplus=a**5-((fos[0]+fos[1])*basis(a,0))[0]+(2+slope*(a-2))*(U*basis(a,0))[0]
assert sp.cancel(Aplus/(a*a*(a-2)**2)-a*(a*a-6*a+10)/(2*(3*a*a-15*a+20)))==0
print('actual harmonic seventh, five-input inverse, eighth calibration and commutator: exact')
from itertools import combinations, permutations
from flint import fmpz_mod_poly_ctx
from math import prod
p=1697; C=fmpz_mod_poly_ctx(p);D=C([-1,20,-120,300,-330,132])
rr=sorted(int(x)for x,m in D.roots()if m==1)
assert rr==[216,337,849,1361,1482]
lab=[(c,rs)for c in rr for rs in combinations([r for r in rr if r!=c],3)]
for c,rs in lab:
 t=c*pow(2,-1,p)%p
 num=prod(2*t-r for r in rs)%p
 den=prod(t-r for r in rs)%p
 assert den!=0 and num!=-4*den%p
assert len(lab)==20
print('20 fully split fixed triples: marker residual is not identically zero')

for c5,c8,c9 in permutations(rr,3):
 a=2*c8*pow(c5,-1,p)%p; b=2*c9*pow(c5,-1,p)%p
 assert a not in (0,1,2) and b not in (0,1,2)
 assert (3*a*b-8*a-8*b+20)%p!=0 and (3*a*a-15*a+20)%p!=0
print('60 fixed distinct clean pairs: actual stage-nine combined equation fails')
print('raw seventh branch requires exactly one raw and one clean at 8/9, then clean10')
