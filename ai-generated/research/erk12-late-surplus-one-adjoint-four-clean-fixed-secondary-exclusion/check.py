"""Exact scalar certificates for propagation at the resonant abscissa and origin."""
import sympy as S
z,w,l,x,y,d,q=S.symbols('z w l x y delta lambda')
B=z*z*(z-2)**2/4
K=-z*z*(6*z*z-23*z+21)/12
J=5*S.integrate(B,z)/4
IJ=S.integrate(J,z)
assert IJ.subs(z,2)==J.subs(z,2)==K.subs(z,2)==S.Rational(1,3)
assert S.expand(IJ-z**4*((z-3)**2+1)/96)==0
assert S.expand(2*S.integrate(K,z)+3*S.integrate(z*B,z)-(2*z-S.Rational(14,5))*J)==0
a,b,c,e,f=S.symbols('a b c e f')
Q=a+b*z+c*z*z;D=e+f*z
N=(z-1)*(z-2)*(z-x)*(z-y)
cs=S.solve(S.Poly(S.cancel((B*Q+K*D)/z**2)-N,z).all_coeffs(),(a,b,c,e,f),dict=True)
assert len(cs)==1 and S.expand((a-7*e/4).subs(cs[0])-2*x*y)==0
eps=5*q*d/4
assert S.expand(-(w+7)*q*d/2+3*w*q*d-(2*l-S.Rational(14,5))*eps-2*(w-l)*eps)==0
print('At normalized e=2, I_J(2)=J(2)=chi_early=1/3. I_J(z) is strictly positive away from 0.')
print('First mismatch at the origin contributes 2xy*delta to the aligned kernel; the next distinct-label difference is 2(w-l)*epsilon.')
p=10000019
D0=lambda t:(132*t**5-330*t**4+300*t**3-120*t*t+20*t-1)%p
rs=[6975565,5512784,5000010,4487236,3024455]
rho=4417259;iv=lambda k:pow(k,-1,p)
assert S.isprime(p) and len(set(rs))==5 and all(not D0(t) for t in rs) and rho*rho%p==15
for t in rs:
    G=[t*(1+j*rho*iv(5))*iv(2)%p for j in (-1,0,1)]
    for u in rs:
        L={0,1,*rs,*G,(1-u*iv(2))%p}
        assert len(L)==11
        assert {(a,2*a%p) for a in L-{0} if 2*a%p in L}=={(iv(2),1),(G[1],t)}
print('All 25 donor/half-clock choices: the only nonzero doubling pairs within the eleven prescribed clocks are (1/2,1) and (t/2,t).')
