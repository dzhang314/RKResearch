"""The augmented original sixth-grade equations confine all later clean stage evaluations."""
import sympy as T
def main():
    X=T.Symbol('X');q=T.Rational;a,b,c=[(5+j*T.sqrt(15))/4 for j in (-1,0,1)];ls=[1,2,a,c,b]
    P=X**2*(X-2)/4;B=(X-2)*P;J=X**3*(3*X**2-15*X+20)/48;D0=-X**2/4-5*X/4+q(7,2);K=T.expand(J+D0*P)
    M=T.expand(X*(X-1)*(X-2)*(X-a)*(X-c));V=[P.subs(X,r) for r in ls];V[1]=1;V[-1]=q(25,256)
    H=[K.subs(X,r) for r in ls];H[-1]=(J+D0*V[-1]).subs(X,b)
    A=T.Matrix([[v*(r-2)*r**i for i in range(3)]+[h,r*h] for r,v,h in zip(ls,V,H)])
    assert T.simplify(A.det())==q(1903125,68719476736)*T.sqrt(15)
    Ai=T.simplify(A.inv());dr=(b-2)*V[-1]-B.subs(X,b);rows=[]
    for op,S in enumerate([K,X*B-M/4,X**5-M]):
        S=T.expand(S);IS=T.integrate(S,X)
        def corr(r,v):return [v,-q(2,3)*v,8*v-q(1,6)*r**6][op]
        def ext(r,v,h):return IS.subs(X,r)+2*S.coeff(X,1)*v+q(4,3)*S.coeff(X,2)*v+S.coeff(X,3)*(2-r)*v+q(4,5)*S.coeff(X,4)*(h-(q(4,3)+r*r-2)*v)+corr(r,v)
        co=T.simplify(Ai*T.Matrix([T.simplify(ext(r,v,h)) for r,v,h in zip(ls,V,H)]))
        if op==1:assert list(co)==[2,0,0,1,0]
        beta=([H[-1],b*(b-2)*V[-1],b**5][op]-S.subs(X,b))/dr
        def val(v,h):return T.factor((X-2)*v*sum(co[j]*X**j for j in range(3))+h*(co[3]+X*co[4])-ext(X,v,h)-q(4,5)*beta*(h-J-D0*v))
        C=val(0,0);rows.append([T.factor(val(1,0)-C),T.factor(val(0,1)-C),-C])
    R=T.Matrix(rows);eq=X**2*(X-2)**2*(X-1)*(4*X-5)**2*(8*X**2-20*X+5)/5568
    assert T.factor(R.det()-eq)==0
    minors=[T.factor(R.extract([i,j],[0,1]).det()) for i,j in [(0,1),(0,2),(1,2)]]
    assert T.Poly(T.gcd_list(minors),X).monic().as_expr()==X-2
    for z,v,h in zip([0,*ls],[0,*V],[0,*H]):
        U=R.subs(X,z);assert T.simplify(U[:,:2]*T.Matrix([v,h])-U[:,2])==T.zeros(3,1)
    U=R.subs(X,2);assert U[:,0]==T.zeros(3,1) and U[1,1]==-q(3,20)
    print('The augmented determinant has exactly the six clean abscissae as roots. The three coefficient minors have monic gcd X-2.')
    print('All six known marked pairs satisfy the equations; at X=2 the cubic is free but chi=1/3 is still forced.')
if __name__=='__main__':main()
