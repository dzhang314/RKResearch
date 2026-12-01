from sympy import Symbol, expand, symbols

a,c,u,v,R,Q,P,e,f,g=symbols("a c u v R Q P e f g")
m2=2*(R+Q+P)-a**2
m3=3*(R*c+Q*u+P*v)-a**3
m4=4*(R*c**2+Q*u**2+P*v**2)-a**4
first=6*(R*(f+g)+Q*e)-a**3
shift=8*(R*c*(f+g)+Q*u*e)-a**4
second=12*(R*(u*f+v*g)+Q*v*e)-a**4
def same(x,y):
    assert expand(x-y)==0,(x,y)
same(3*shift-4*c*first,24*(u-c)*Q*e-a**3*(3*a-4*c))
same(second-2*v*first,12*R*(u-v)*f-a**3*(a-2*v))
same(3*m4-4*(c+v)*m3+6*c*v*m2,12*Q*(u-c)*(u-v)-a**2*(3*a**2-4*a*(c+v)+6*c*v))
same((3*a-4*c)*(a-2*v)-(3*a**2-4*a*(c+v)+6*c*v),2*v*(c-a))
same((-3*m4+4*(a+u)*m3-6*a*u*m2).subs({c:a,v:a}),a**3*(2*u-a))
r1=24*(a-u)*R*(f+g)-a**3*(3*a-4*u)
r2=12*R*(a-u)*(a-v)-a**2*(3*a**2-4*a*(u+v)+6*u*v)
same(-(a-v)*r1+a*r2+12*R*(a-u)*(a-v)*(2*(f+g)-a),a**3*v*(a-2*u))
print("quiet five-tail elimination, coordinate repeat, and both scale-two edges passed")
