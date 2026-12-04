"""Exact algebra in Q and two real quadratic fields, no external numerical data."""
import sympy as S
x,y,t,z,r,e=S.symbols('x y t z r e')
L=y*y-4*y+1;Z=-y*(y+1);R=y**3*(y-2)*(y+1)**2*(5*y*y-14*y+5)
p=y**3*(y-2)/(1-2*y);q=Z/L;u=R/L**4
def primitive(f):return S.primitive(S.cancel(f),x)[1]
def check():
    N=x*(x-1)*(x*x-x+S.Rational(1,5))
    f1=primitive(((1-2*y)*N.subs(x,x*y)-y**3*(y-2)*N)/x)
    f2=primitive((L**4*N.subs(x,x*q)-R*N)/x)
    rr=S.factor(S.resultant(f1,f2,x));target=y**6*(y-2)**3*(y-1)**3*(y+1)*(y*y-3*y+1)**2*(y*y-y+1)*(5*y*y-14*y+5)
    assert S.cancel(rr/target)==-S.Rational(1728,625)
    for d in (-1,1):
        h=(3+d*S.sqrt(5))/2;v=S.Rational(1,2)-d*S.sqrt(5)/10
        F=S.Poly(f1.subs(y,h),x,extension=True);G=S.Poly(f2.subs(y,h),x,extension=True);J=F.gcd(G).as_expr()
        assert S.simplify(J-(x-v)**2)==0 and S.simplify(N.subs(x,v))==0
    print('nonzero roughs: exact quartic-shape resultant; both golden branches force a zero first mark')
    H=t*(t-1)*(t-y)*(t-q);eta=-(y-1)**2/(10*(y-2));g=S.factor(S.integrate(H,(t,0,1))+eta)
    assert S.factor(g-y*(y+1)*(3*y*y-7*y+3)/(20*(y-2)*L))==0
    for d in (-1,1):
        h=(7+d*S.sqrt(13))/6;v=S.simplify(q.subs(y,h));pp=S.simplify(p.subs(y,h));qq=S.simplify(u.subs(y,h))
        B=(t-1)*(t-h)*(t-v);C=S.Poly(S.interpolate([(1,1),(h,pp),(v,qq)],t),t,extension=True).as_expr()
        I=lambda f:S.integrate(S.expand(f),(t,0,e))
        G=S.Poly(I(t*(t-e)*B),e,extension=True)
        F=S.Poly(B.subs(t,e)*I(t*C)-C.subs(t,e)*I(t*B),e,extension=True)
        assert G.gcd(F).as_expr()==e**3
    print('zero fourth rough: exact scalar factor 3y²−7y+3; measured-row gcd e³ at both real roots')
if __name__=='__main__':check()
