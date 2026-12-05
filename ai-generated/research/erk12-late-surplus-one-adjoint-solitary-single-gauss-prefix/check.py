"""A universal original fixed-row obstruction, with field-degree separation."""
import sympy as S
def main():
    x,z=S.symbols('x z');B=x*x*(x-2)**2/4
    D=-x*x/4-5*x/4+S.Rational(7,2)
    J=x**3*(3*x*x-15*x+20)/48;P=x*x*(x-2)/4
    K=-x*x*(6*x*x-23*x+21)/12
    assert not S.expand(K-J-D*P)
    I=lambda y:S.integrate(y,(x,0,z))
    h=3*z*z-15*z+20;m=z*(5*z*z-24*z+30)/(2*h)
    assert not S.cancel(I(x*B)/I(B)-m)
    T=5*z**3-36*z*z+90*z-80
    assert not S.cancel((m-2)*I(K)-D.subs(x,m)*I(B)-z**4*(z*z-6*z+10)*T/(192*h))
    assert S.discriminant(h,z)<0 and S.discriminant(z*z-6*z+10,z)<0
    assert 5%11 and all(int(T.subs(z,i))%11 for i in range(11))
    A=5*z*z-24*z+30
    assert S.Matrix([[A.coeff(z,j),h.coeff(z,j)] for j in (1,2)]).det()!=0
    rt=S.sqrt(15);a=(15+2*rt)/33;c=(15-2*rt)/33
    lob=(2*z-1)*((2*z-1)**2-a)*((2*z-1)**2-c)
    assert not S.expand(lob*S.Rational(33,8)-(132*z**5-330*z**4+300*z**3-120*z*z+20*z-1))
    print('The fixed-row kernel factors into a nonvanishing quadratic times the irreducible cubic 5z^3-36z^2+90z-80.')
    print('The preceding Gaussian/fixed ratio would have degree three, impossible in the tower of three quadratic extensions containing all these physical abscissae.')
if __name__=='__main__':main()
