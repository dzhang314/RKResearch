"""Exact characteristic-zero receipts for the ninth-row nonfixed pole."""
import sympy as s

a, e, z, r, v = s.symbols("a e z r v")
P = lambda x: 3*x**2 - 15*x + 20
W0 = lambda x: -x**3*P(x)/12
D = lambda x: x**2*(x-1)*(3*x-7)/3
L = lambda x, q: -(x-2)*(3*q-8)/P(q)
Wp = -s.Rational(4, 3)
Z = 4/(5*a**2*(a-2)**2)
f = 3*a**3 - 3*a**2 - 10*a + (40-15*a)*e
g = 6*a**3 - 26*a**2 + 30*a - 5*(a-2)**2*e

def zero(expr):
    assert s.cancel(expr) == 0

zero(-s.Rational(1,5)+Z*(W0(a)-D(a)+Wp*a**2*(2-a)/4)-L(e,a)+f/(5*P(a)))
m4 = (a**5-W0(a))/5
q_combined = (2*m4 + a**4 - 8*a**3/3 - a**6/6)/W0(a)
combined = 2+(e-2)*(q_combined-2)/(a-2)
zero(combined-(4*a+6)/5+2*g/(5*P(a)))
zero(s.resultant(f,g,e)-5*a*((a-3)**2+1)*P(a))
assert s.discriminant(P(a),a) == -15

zv, wq = z**2*(2-z), W0(z)
raw_z_tap = z*(z-2)/(4*(z-1))
raw_t_tap = z**2*(3*z**2-4*z*z-8*z+12*z)/(12*(z-1))
sv_q = (-3*raw_t_tap+(z*z-4)*zv*raw_z_tap)/wq
sv = lambda x: 3+3*(x-2)*(z-2)**2/P(z)
zero(sv_q-sv(z))
m4q = (z**5-wq)/5
s5q = ((z+3)*m4q-(3*z+2)*z**4/4+2*z*z**3/3-z**6/6)/wq
s5 = lambda x: -(x*(z-2)**2+z*z-7*z+12)/P(z)
zero(-1+(e-2)*(1+s5q)/(z-2)-s5(e))

m1=(r*r-v)/2
m2=(r**3-v)/3
m3=(r**4+v*(r-2))/4
m4=(z+3)*m3-(3*z+2)*m2+2*z*m1
wu=r**5-5*m4+v*(r*r+r-3)
tap = lambda a: -1/(5*a*s.prod(a-b for b in (1,2,z,r) if b != a))
az=(1+tap(1)-(r-2)*v*tap(r))/((z-2)*zv)
ap=(tap(1)+zv*az+v*tap(r))/4
vfit=lambda x: r-5*r*(r-1)*(sv(x)-z-2)
zero((z+2+(z-1)*tap(1)+(r-z)*(r-2)*v*tap(r)-sv(e)).subs(v,vfit(e)))
aw=s.factor(az*D(z)+tap(r)*wu+(tap(2)-ap)*Wp+(tap(z)-az)*wq-L(e,z))

r1=-(z-2)*(3*z*z-10*z+10)/P(z)
zero((r+5*s5(1)+3+z).subs(r,r1))
zero(s.factor(aw.subs(v,vfit(1)).subs(e,1)).subs(r,r1)+z*(3*z*z-13*z+15)/P(z))
assert s.discriminant(3*z*z-13*z+15,z) == -11

gate=(5-2*z)*r+3*z*z-11*z+10
zero(r+5*s5(r)+3+z-z*gate/P(z))
zero(aw.subs(v,vfit(r)).subs(e,r)+6*z*gate/(5*P(z)))
assert gate.subs(z,s.Rational(5,2)) == s.Rational(5,4)
r2=(z-2)*(3*z-5)/(2*z-5)
zero(gate.subs(r,r2))
zero(((z-r)/(2-r)*wq/Wp).subs(r,r2)-z**3*(z*z-6*z+10)/16)
zero(r2-1-(3*z*z-13*z+15)/(2*z-5))
zero(r2-2-P(z)/(2*z-5))
zero(r2-z-(z*z-6*z+10)/(2*z-5))
print("u-first positive resultant; q-first t-pole positive quadratic; fourth-block rational gates")
