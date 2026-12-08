"""Exact equivalence of the two scalar moment laws, and the two coefficient reconstructions."""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")
import sympy as s
p,m2=s.symbols('p m_2')
q3=(1,3,8,20);q4=(2,3,4,5)
weights=[s.Rational(a,b) for a,b in zip(q3,q4)]
assert weights==[s.Rational(1,2),1,2,4]
m=[s.Rational(j,2)*m2*p**(j-2) for j in range(2,6)]
assert all(s.expand(m[i]/q3[i]-m2*(p/2)**i)==0 for i in range(4))
assert s.expand(m[1]/3-p*m[0]/2)==0
assert s.expand(m[2]-2*p*m[1]+p*p*m[0])==0
assert s.expand(m[3]-2*p*m[2]+p*p*m[1])==0
a=s.symbols('a:4');b=s.symbols('b:4')
a4=[a[i]*weights[i] for i in range(4)];b4=[b[i]*weights[i] for i in range(4)]
def minors(v):
    return [v[0]*v[2]-v[1]**2,v[0]*v[3]-v[1]*v[2],v[1]*v[3]-v[2]**2]
assert [s.expand(u-k*v) for u,k,v in zip(minors(a4),[1,2,4],minors(a))]==[0,0,0]
def chow(a,b):
    w=lambda i,j:a[i]*b[j]-a[j]*b[i]
    return s.Matrix([[w(2,3),-w(1,3),w(1,2)],
                    [-w(1,3),w(1,2)+w(0,3),-w(0,2)],
                    [w(1,2),-w(0,2),w(0,1)]]).det()
assert s.expand(chow(a4,b4)-8*chow(a,b))==0
D,E,B,Ps,tau=s.symbols('D E B Ps tau', nonzero=True)
Mx=-B/D
delta=(Ps-tau*(Mx-5*E))/E
assert s.cancel(delta-5*tau-(D*Ps+tau*B)/(D*E))==0
r,k,z,Mr,d,n=s.symbols('r k z Mr d n')
Cs=r**2*k**2/(2*Mr)
V0=1+(r-1)*(2*z+1-3*r)
taur=r*(V0-5*(r-1)*Cs)*k/Mr
W=2*n*n
assert s.cancel((W*Cs-r*k*k*d*n).subs(n,Mr*d/r))==0
assert s.cancel((W*taur-(2*k*V0*d*n-5*r*(r-1)*k**3*d*d)).subs(n,Mr*d/r))==0
assert set(range(1,6))=={1,3,4}|{2,5}
assert set(range(2,8))=={2,4,5}|{3,6,7}
print('q4 scaled moments are q3 scaled moments at half the parameter, including zero row')
print('three minors scale by 1,2,4 and the two-row incidence determinant by 8')
print('both original scalar coefficient normalizations transport with every physical denominator paid')
