"""Exact symbolic original old-clock compatibility and singular rank dispatch."""
from sympy import Matrix, Poly, Rational as Q, factor, rem, symbols, simplify
X,p,h,t=symbols("X p h t")
J5=(X**5-Q(5,2)*X**4+Q(25,11)*X**3-Q(10,11)*X**2+Q(5,33)*X-Q(1,132))
JP=66*p*p-18*p+1
HP=66*h**4-132*h**3+84*h*h-18*h+1
T=1-X;P2=X*X-X+p;Q3=(X-Q(1,2))*(X**2-X+Q(3,11)-p)
def mod(f):
    a,b=f.as_numer_denom()
    return rem(a,JP,p)/b
def modh(f):
    a,b=f.as_numer_denom()
    return rem(a,HP,h)/b
def IX(f):
    return sum(c*X**(k+1)/(k+1)for (k,),c in Poly(f,X).terms())
def I(f):
    return IX(f).subs(X,1)
def laws(R):
    L=rem(IX(X*R)-(X-h)*X*R/6,P2,X)
    return [I(T*Q3*(X-h)*X**(j+1)*R) for j in (0,1)]+[L.coeff(X,i)for i in (0,1)]
assert mod(P2*Q3-J5)==0
assert all(I(T*X**(j+1)*J5)==0 for j in range(5))
print("monic degree-five XT Jacobi and both complementary symmetric-pair factorizations")
A=Matrix.hstack(*[Matrix(laws(X**k))for k in range(4)])
r=Matrix(laws(X**4))
Delta=(66*p-4)*(h*h-h+p)/2212987392000
assert mod(A.det()-Delta)==0
R=P2*(X**2-Q(2,3)*X+p/3)
assert all(mod(a)==0 for a in laws(R))
assert simplify(JP.subs(p,Q(2,33)))!=0
print("original four x-coefficient rows: live determinant (66p-4) P2(h)/2212987392000")
print("regular solution P2(X)*(X^2-(2/3)X+p/3) checked in all four original equations")
RA=X**4-2*X**2*(2*h*h-4*h+3)/3 + X*(1-h)-(132*h**3-246*h*h+114*h+1)/198
RB=X**3+4*X**2*(h-2)/5-3*X*(h-1)*(h+1)/5-2*h*(h-1)**2/5
AA=A.subs(p,h-h*h)
for K in (RA,RB):
    assert all(modh(v.subs(p,h-h*h))==0 for v in laws(K))
    assert modh(K.subs(X,1-h))==0
    factor0=3 if K is RA else 5
    assert modh(K.subs(X,h)-h*(2*h-1)**2/factor0)==0
dr=AA.extract([0,2,3],[0,1,2]).det()
expected=-(33*h**3-54*h*h+24*h-2)/3991680
assert modh(dr-expected)==0
assert Poly(HP,h).gcd(Poly(expected,h)).degree()==0
assert Poly(HP,h).count_roots(-100,100)==4
assert HP.subs(h,0)*HP.subs(h,Q(1,2))*HP.subs(h,1)!=0
assert Poly(HP,h).intervals(eps=Q(1,10000))
print("singular quartic has four simple real roots, all degree-three rank minor coprime")
print("singular affine R4=R0+t R1; R4(1-h)=0 and R4(h)=h(2h-1)^2(5+3t)/15")
S0,S1=(Poly(v,X).div(Poly(X+h-1,X))[0].as_expr()for v in (RA,RB))
tau=-(2772*h**3-4356*h*h-4189*h+9149)/3963
m0,m1=(modh(IX(X*v).subs(X,1-h))for v in (S0,S1))
assert Poly(m1,h).gcd(Poly(HP,h)).degree()==0
assert modh(m0+tau*m1)==0
S=modh(S0+tau*S1)
Sref=X**3+(-2772*h**3+4356*h*h+226*h-5186)*X**2/3963+(3168*h**3-9130*h*h+3516*h+2530)*X/6605+(-2151*h**3+4135*h*h-2012*h+16)/6605
assert modh(S-Sref)==0
assert modh(RA+tau*RB-(X+h-1)*Sref)==0
assert modh(IX(X*(X+h-1)*Sref).subs(X,1-h))==0
assert modh(IX(X*Sref).subs(X,1-h))==0
print("literal y-last proportionality unique t; its denominator coprime to all four h roots; both exact primitive contacts")
