"""Two exact primitive measurements and the positive fixed-node ratio obstruction over Q."""
import sympy as S
X,Y,t,r=S.symbols('X Y t r')
def equal(a,b):
    if S.cancel(a-b)!=0:raise ArithmeticError(str(S.factor(a-b)))
def need(a,msg):
    if not a:raise ArithmeticError(msg)
prim=lambda f:S.integrate(f,X)
P=1-3*X/t+(4/t-2)*X**2
k=X*(X-1)*(X-S.Rational(1,2))
H=prim((X-t)*k); W=X*(X-1)*(X-t)*P
I=prim(H);J=prim(W)
# This is the formal-model reason that the true commutator is a pure of grade six.
equal(X*H,prim(X*(X-t)*k)+I)
iy=I.subs(X,Y);jy=J.subs(X,Y)
f=S.cancel(120*iy/Y**3)
g=S.cancel(60*t*jy/Y**2)
A=6*Y**2-15*Y+10
B=Y*(4*Y**2-9*Y+5)
equal(f,B-t*A)
equal(A,6*(Y-S.Rational(5,4))**2+S.Rational(5,8))
T=B/A
L=48*Y**5-324*Y**4+890*Y**3-1245*Y**2+880*Y-250
equal(S.resultant(g,f,t),-Y**2*(2*Y**2-6*Y+5)*L)
equal(2*Y**2-6*Y+5,2*(Y-S.Rational(3,2))**2+S.Rational(1,2))
pL=S.Poly(L,Y)
need(pL.count_roots(-S.oo,S.oo)==1 and pL.count_roots(S.Rational(195,100),S.Rational(196,100))==1,'real quintic root count')
for factor in (Y,B,A,B-A):
    need(S.gcd(pL,S.Poly(factor,Y)).degree()==0,'scale/denominator guard')
cross=I.subs(X,r*Y)*W.subs(X,Y)-J.subs(X,r*Y)*H.subs(X,Y)
num,den=S.cancel(cross.subs(t,T)).as_numer_denom()
need(S.gcd(pL,S.Poly(den,Y)).degree()==0,'cross-product denominator')
rem=S.rem(num,L,Y)
res=S.Poly(S.resultant(L,rem,Y),r)
need(not res.is_zero,'identically zero resultant')
q=S.Poly(r,r);u=S.Poly(r-1,r)
red=res.exquo(q**10*u**10).primitive()[1]
need(red.degree()==10,'primitive extra factor')
D=(X-1)*(132*X**5-330*X**4+300*X**3-120*X**2+20*X-1)
fixedraw=S.Poly(S.resultant(D,D.subs(X,r*X),X),r).sqf_part()
ratios=fixedraw.exquo(u)
need(ratios.degree()==30 and S.gcd(ratios,res).degree()==0,'fixed-ratio gcd')
print('Two primitive identities; first receiver quintic has exactly one real root in (1.95,1.96).')
print('Second receiver resultant = nonzero scalar * r^10 (r-1)^10 * degree-ten factor; every denominator guarded.')
print('Distinct positive fixed-node ratio polynomial degree 30; exact characteristic-zero gcd = 1.')
print('Every M=13 multidirty tableau in the named chart excluded. Solitary dirty and smaller charts remain.')
