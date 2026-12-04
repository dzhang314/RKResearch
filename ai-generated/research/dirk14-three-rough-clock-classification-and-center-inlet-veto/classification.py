from roughcanonical import *
def verify():
    U=y*y-4*y+1;zz=-y*(y+1)/U;rr=y**3*(y-2)*(y+1)**2*(5*y**2-14*y+5)/U**4
    ee=fac(e.subs(r,pr));den=4*y**2*z+y**2-13*y*z+y+4*z
    assert fac(ee-3*z**3*(y-z)*(z-1)*(z*U+y*(y+1))**2/((2*y-1)*den**2))==0
    assert fac(pr.subs(z,zz)-rr)==0 and fac(num.subs({r:rr,z:zz}))==0
    assert fac(s.resultant(s.diff(num,r),num.subs(r,0),z)+18*y**4*(y-2)*(y+1)**3*(2*y-5)*(5*y-2)*(y**2-3*y+1))==0
    for a,v in [(-1,0),(s.Rational(5,2),s.Rational(5,2)),(s.Rational(2,5),1)]:
        di=s.diff(num,r).subs(y,a);assert s.degree(di,z)==1 and s.simplify(di.subs(z,v))==0
    for a in ((3-s.sqrt(5))/2,(3+s.sqrt(5))/2):
        v=s.simplify(zz.subs(y,a));R=s.simplify(rr.subs(y,a));di=s.diff(num,r).subs(y,a)
        assert s.degree(di,z)==1 and s.simplify(di.subs(z,v))==0 and s.simplify(num.subs({y:a,z:v,r:0}))==0
        ev=s.factor(s.together(e).as_numer_denom()[0].subs({y:a,z:v}),extension=True);q=s.Poly(ev,r)
        assert q.degree()==2 and s.simplify(ev-q.LC()*(r-R)**2)==0
    print('exact three-rough square, resultant, exceptional pair collisions, and both golden branches')
