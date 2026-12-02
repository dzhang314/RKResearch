"""Two original-moment rank constraints for the actual u-before-copies chart."""
from sympy import symbols, Rational as Q, factor, solve

def proportional():
    s,u,l,k=symbols('s u lam k')
    e1=l*u*u/2+k*u-Q(1,2)
    e2=l*u**3/3+k*u*u-Q(1,3)
    e3=l*u**4/4+k*u**3-Q(1,4)
    sol=solve([e1,e2],[l,k])
    assert sol[l]==(3*u-2)/u**3 or factor(sol[l]-(3*u-2)/u**3)==0
    assert factor(sol[k]-(1-u)/u**2)==0
    assert factor(e3.subs(sol)+(u-1)**2/4)==0
    print('true p/u proportional old reads give literal failed moment −(u−1)^2/4')

def duplicate():
    s,d_p,d_s,b=symbols('s d_p d_s b')
    d_a=-s*s/2
    A=(s*s/2+d_s-b)/s
    e1=A*s*s+b-s**3/3
    f1=A*d_a+b*d_p
    assert factor(e1-(2*s/3)*d_s-(s/3)*(d_s-d_a)-(1-s)*b)==0
    assert factor(f1.subs(b,0)+(s/2)*(d_s-d_a))==0
    q=symbols('q')
    assert -q/2==q*(-Q(1,2))
    print('same-clock f=0 gives an actual origin-only first copy in both duplicate branches')

if __name__=='__main__':
    proportional()
    duplicate()
