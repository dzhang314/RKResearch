"""Affine evaluation at the exceptional fibre, the universal cubic prefix, and three-point signed-moment geometry."""
import sympy as S
def main():
    u,z=S.symbols('u z');w1=4*(1+2*u)/3;w2=(1-u)/3
    assert not S.expand(w1+2*w2-2-2*u) and not S.expand(w1+4*w2-S.Rational(8,3)-4*u/3)
    h=2*(1-2)*u+w1/4;k=w1+16*w2-S.Rational(32,5)
    assert not S.expand(h-(1-4*u)/3) and not S.expand(k-(S.Rational(4,15)-8*u/3))
    v=z*z*(z-2)/4;J=z**3*(3*z*z-15*z+20)/48
    h0=J-(S.Rational(5,4))*(z+z*z/5-S.Rational(26,15))*v
    assert not S.factor(h0+z*z*(z-1)*(6*z-13)/12)
    gp=[(5+a*S.sqrt(15))/4 for a in (-1,0,1)];Q=S.prod(z-q for q in gp)
    G=lambda g:S.expand((g-2)*Q.diff(z).subs(z,g))
    V=lambda a:S.expand(v.subs(z,a))
    H=lambda a:S.expand(h0.subs(z,a))
    C=lambda a:S.expand(H(a)+4*V(a)/3)
    pole=S.simplify(5*G(gp[0])*V(gp[0]));assert S.simplify(5*G(gp[2])*V(gp[2])-pole)==0
    w=S.simplify(pole/(8*G(gp[1])));c=S.simplify(-5*(C(gp[0])+C(gp[2]))/8)
    assert w==S.Rational(25,256) and c==-S.Rational(25,384)
    g=gp[1];pred=S.factor(J.subs(z,g)-S.Rational(5,4)*(g+g*g/5-S.Rational(26,15))*w)
    assert S.factor(c-4*w/3-pred)==-S.Rational(1875,4096)
    print('Two-class affine Simpson values and the common first-four quartic identities verified without assuming either cubic value is zero.')
    print('Both Gaussian extremes aligned: middle v=25/256, H=-25/128; the required clean-prefix fifth value differs by -1875/4096.')
if __name__=='__main__':main()
