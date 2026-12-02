"""Independent exact moment checks for the true completion-order obstruction."""
from sympy import Matrix,Rational as Q,Symbol,symbols,solve,factor,integrate

def rank_one():
    x,y,l,k=symbols('x y lam k')
    F=[l*x**(j+1)/(j+1)+k*x**j-y**(j+1)/(j+1)for j in (1,2,3)]
    determinant=Matrix([[x*x/2,x],[x**3/3,x*x]]).det()
    assert determinant==x**4/6
    out=solve(F[:2],[l,k])
    assert factor(F[2].subs(out)+y*y*(y-x)**2/4)==0
    print('true rank at most one: exact first-two pure-moment residual')

def rank_two():
    t,r,c,A,B=symbols('t r c A B')
    def fn(x):return A*(x-r*(x-1-c)/t)+B*(t*x*x/(x-c)-(x-1)*r)
    assert factor(fn(3)-2*fn(4)+fn(5)-2*B*t*c*c/((3-c)*(4-c)*(5-c)))==0
    assert factor((fn(4)-fn(3)).subs(B,0)-A*(t-r)/t)==0
    # These are the three original equations for c=3 after m1=m2=0.
    m3=symbols('m3')
    m=[0,0,0,m3,4*t*m3,10*t*t*m3]
    D=[m[j]-A*((j+1)*m[j]-j*r*m[j-1])-B*((j+1)*m[j+1]-j*r*m[j])
        for j in (2,3,4)]
    assert factor(D[0]+3*B*m3)==0
    assert factor(D[1].subs(B,0)-m3*(1-4*A))==0
    assert factor(D[2].subs({B:0,A:Q(1,4)})-m3*(r-t))==0
    T=Symbol('T')
    assert integrate(T*T*(T-1),(T,0,1))==-Q(1,12)
    print('true full rank: regular and singular signed moment recurrences and final reciprocal contradiction')

if __name__=='__main__':
    rank_one()
    rank_two()
