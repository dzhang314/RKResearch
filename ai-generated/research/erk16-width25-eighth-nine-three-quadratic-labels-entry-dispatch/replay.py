from fractions import Fraction as F
from poly import ring

a,z,r,rho,ka,kz,n0,n1,x=ring(9)
# K_i times the common denominator a-z on the two actual fibres.
K0,K1,K2=ka-kz,a*ka-z*kz,a**2*ka-z**2*kz
assert K2==(a+z)*K1-a*z*K0
assert (4*K2-2*r*r*K0)-(F(8,3)*r*(a+z)-4*a*z-2*r*r)*K0==4*(a+z)*(K1-F(2,3)*r*K0)
# If z != 0, the two calibrated k's have common denominator a*z.
K0num=(ka-kz).sub(4,-z).sub(5,-a-2*rho*(z-a))
K1num=(a*ka-z*kz).sub(4,-z).sub(5,-a-2*rho*(z-a))
assert K0num==(a-z)*(1-2*rho)
assert K1num==-2*rho*z*(a-z)
assert 16*(a+z)**2-72*a*z==8*(2*a-z)*(a-2*z)
assert (3*r*r-4*(a+z)*r+6*a*z).sub(1,0).sub(2,F(3,2)*a)==F(3,4)*a*a
print("Two-fibre primitive, reflected late clock, and signed discriminant identities: exact.")
