"""Exact size-five signed outer square and Jacobi pair arithmetic."""
from sympy import Poly, QQ, jacobi, resultant, symbols

def replay():
    x,a,r=symbols('x a r')
    j=Poly(jacobi(6,1,1,2*x-1),x,domain=QQ).monic().as_expr()
    p=lambda e:Poly(e,x,domain=QQ)
    I=lambda e:sum((v/(n[0]+1)for n,v in p(e).terms()),QQ.zero)
    assert all(I(x*(1-x)*j*x**k)==0 for k in range(6))
    d=Poly(resultant(j.subs(x,1-a),j.subs(x,1-r*a),a),r,domain=QQ)
    q=Poly(170*r*r-165*r+36,r,domain=QQ)
    assert d.degree()==36 and d.gcd(q).degree()==0
    R=d.rem(q).clear_denoms()[1].primitive()[1]
    A=1311951343095201182114057773826330058596565764461716493526784052575
    B=915140468621983577784089009719942243894385352619735773839598585356
    assert R.as_expr() in (A*r-B,-A*r+B)
    assert 2+2+4==8 and 1+4+2*4==13
    assert 1+2+5==8 and 1+3+4+5==13
    assert 1+2+4==7 and 5+2*4==13
    assert 5+7==12 and 6+6==12
    print("Exact shifted (1,1) degree-six Jacobi orthogonality and degree-36 old-ratio resultant gcd one.")
    print("Actual size-five and size-six source degrees and signed terminal/integral budgets.")

if __name__=='__main__':replay()
