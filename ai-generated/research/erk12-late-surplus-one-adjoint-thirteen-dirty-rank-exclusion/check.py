"""The same original grade-six defect would have two different dirty-fibre slopes."""
import sympy as T
def main():
    X=T.Symbol('X');q=T.Rational;a,b,c=[(5+j*T.sqrt(15))/4 for j in (-1,0,1)];ls=[1,2,a,c,b]
    P=X**2*(X-2)/4;B=(X-2)*P;J=X**3*(3*X**2-15*X+20)/48;D0=-X**2/4-5*X/4+q(7,2);K=T.expand(J+D0*P)
    M=T.expand(X*(X-1)*(X-2)*(X-a)*(X-c));S=T.expand(X*B-M/4)
    V=[P.subs(X,r) for r in ls];V[1]=1;V[-1]=q(25,256)
    H=[K.subs(X,r) for r in ls];H[-1]=(J+D0*V[-1]).subs(X,b)
    def ext(r,v,h):
        return T.integrate(S,(X,0,r))+2*S.coeff(X,1)*v+q(4,3)*S.coeff(X,2)*v+S.coeff(X,3)*(2-r)*v+q(4,5)*S.coeff(X,4)*(h-(q(4,3)+r*r-2)*v)-q(2,3)*v
    ys=T.Matrix([T.simplify(ext(r,v,h)) for r,v,h in zip(ls,V,H)])
    A=T.Matrix([[v*(r-2)*r**i for i in range(3)]+[h,r*h] for r,v,h in zip(ls,V,H)])
    assert T.simplify(A.det())==q(1903125,68719476736)*T.sqrt(15)
    assert T.simplify(A*T.Matrix([2,0,0,1,0])-ys)==T.zeros(5,1)
    db=(b-2)*V[-1]-B.subs(X,b);fb=b*(b-2)*V[-1]
    assert db==-q(75,256) and H[-1]==q(4825,12288)
    assert T.simplify(q(4,5)*(S.coeff(X,4)+(fb-S.subs(X,b))/db))==q(23,20)
    print('The five clean rows give the unique polynomial pair Q=2,D=1; the exact evaluation determinant is 1903125*sqrt(15)/68719476736.')
    print('At the first new dirty fifth-grade value, the original slope is instead 23/20; the required simultaneous equality fails.')
if __name__=='__main__':main()
