"""Guard-independent moment identities for the singular quartic alias proof."""
from sympy import Matrix,Rational,expand,integrate,symbols
r,c,x=symbols('r c x')
F=Matrix([[2,0,0],[0,3,0],[0,0,4]])
mu=F.inv()*Matrix([c,c*r,c*r*r])
assert expand(mu[2]-r*mu[1]+c*r*r/12)==0
print('triple of actual derivative moments implies m(Y^3−rY^2) = -c r^2/12')
assert [integrate(x*(x-1)*x**i,(x,0,1))for i in (1,2,3)]==[
    -Rational(1,12),-Rational(1,20),-Rational(1,30)]
print('all three exact continuous K-moments are nonzero')
