import sympy as s

a,b,c,q,y = s.symbols("a b c q y", nonzero=True)
rho = a*y+b*y**2+c*y**3
D = lambda p:s.diff(y*p,y)
reads = [(b*b-3*a*c)/(3*a*a), -b/(3*a), s.S(1), -2*b/(3*c)]
read = lambda p:sum(s.expand(p).coeff(y,i+1)*r for i,r in enumerate(reads))
assert all(s.cancel(read(p))==0 for p in [rho,y*rho,s.integrate(rho,y)])
assert s.cancel(read(D(rho))-(6*a*c-b*b)/(3*a))==0
assert s.cancel(read(D(y*rho))+b/3)==0
ratio = a*b/(b*b-6*a*c)
assert s.factor((10*a+5*b*ratio+3*c*ratio**2)*(b*b-6*a*c)**2/a
                -3*(b*b-5*a*c)*(5*b*b-24*a*c))==0
assert s.Rational(1,2)-s.Rational(4,3)+s.Rational(10,12)==0
qp = [s.Rational(10,3),s.Rational(5,3),s.S(1),s.Rational(2,3)]
assert [v*(i+2)*(i+3) for i,v in enumerate(qp)]==[20]*4
rho0=y*(1-5*y+5*y*y)
assert [s.integrate(rho0*y**i,(y,0,1)) for i in [0,1,2]]==[s.Rational(1,12)]*3
assert all(s.integrate((1-y)*rho0*y**i,(y,0,1))==0 for i in [0,1])
J=s.integrate(rho0,y)
assert s.integrate(J,(y,0,1))==0 and s.integrate((1-y)*J,(y,0,1))==0
print("fixed-repeat Jacobi density: exact factor, primitive and two-node moments")
