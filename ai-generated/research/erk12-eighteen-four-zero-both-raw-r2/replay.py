"""Exact row factorizations for all three localized h chronologies."""
import sympy as S

x, y, z, v, d = S.symbols("x y z v d")
H_a = 3-2*y
gam = y*y*(2*y-3)/4
rows_a = [
    (S.Rational(2,3), y*(y-1), x*x*(S.Rational(1,2)-x/3)*v+d/3),
    (1-(y-1)*(x-1)/H_a, y*(y*y-1), x*x*(S.Rational(1,2)-x*x/4)*v+d/2),
    (-S.Rational(1,2)-(x-1)/H_a, y/4+gam, -x*x*v/8-d/4),
]
H_b = 3*y-2
zeta, eta, k, l, kap = -H_b/(4*y), -y*y/4, y/H_b, -y*(y-1)/H_b, 4*y/3-2
rows_b = [
    (-kap, y*(y-1), x*x*(S.Rational(1,2)-x/3)*v+d/3),
    (-(y*y-2+l*(x-y)), y*(y*y-1), x*x*(S.Rational(1,2)-x*x/4)*v+d/2),
    (2*zeta-k*(x-y), eta-zeta*y, zeta*(x*x*v/2+d)),
]


def check(a, b):
    assert S.cancel(a-b) == 0


def gates(rows, m1, m2, det, candidates):
    A, B, C = rows[0]
    D, E, F = rows[1]
    G, I, J = rows[2]
    check(A*E-B*D, m1)
    check(A*I-B*G, m2)
    check(S.det(S.Matrix(rows)).subs(d,0), det)
    for clock, defect, response, taps in candidates:
        for a,b,c in rows:
            check((a*response+b*taps+c).subs({x:clock,d:defect}),0)


a1, a2 = 3*x*y-3*x-4*y*y+5*y, 3*x-2*y*y+y
fac = y*(y-1)/(3*H_a)
gates(rows_a, fac*a1, fac*a2, v*x*x*y*(x-1)*(x-y)**2*(y-1)/(4*H_a),
      [(0,0,0,0),(1,d,-v/4-d/2,0),(y,0,gam*v,0)])
check(a1.subs(x,(2*y*y-y)/3), y*(y-2)*(2*y-3))

b1, b2 = 3*x*y-3*x-5*y+4, 3*x*y+y-2
fac = y*(y-1)/(3*H_b)
g1 = zeta*(v+2*d)
gates(rows_b, -y*fac*b1, fac*b2,
      v*x*x*y*y*(x-1)**2*(x-y)*(y-1)/(4*H_b),
      [(0,0,0,0),(1,d,g1,(v/2+d+2*g1)/y),(y,0,eta*v,0)])
check(b1.subs(x,(2-y)/(3*y)), -(2*y-1)*(3*y-2)/y)

H_c = 3*y-2*z
k, l = y/H_c, -y*(y-z)/H_c
gamma = z*z*(2*z-3*y)/(4*y)
rows_c = [
    (2*y/3, z*(z-y), x*x*(y/2-x/3)*v+(y-S.Rational(2,3))*d),
    (y*y-l*(x-y), z*(z*z-y*y), x*x*(y*y/2-x*x/4)*v+(y*y-S.Rational(1,2))*d),
    (2*eta/y-k*(x-y), gamma-eta*z/y, eta/y*(x*x*v/2+d)),
]
check(S.det(S.Matrix(rows_c)).subs(x,1),
      y*z*(2*d+v)*(y-1)*(y-z)*(z-1)**2/(4*H_c))
print("three reverse chronology exception gates and legal A/B receiver values")
