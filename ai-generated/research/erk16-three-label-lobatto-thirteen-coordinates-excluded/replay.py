from sympy import Matrix, Poly, cancel, diff, factor, integrate, symbols
x, z = symbols("x z")
def monic_weight_x(n):
    return Poly(cancel(diff(x**(n+1)*(x-1)**n, x, n)/x), x).monic().as_expr()
Q = [monic_weight_x(3), monic_weight_x(4)]
assert all(integrate(x**j*P, (x,0,1)) == 0 for P in Q for j in (1,2,3))
M = Matrix([[integrate(x**k*(x-1)*P, (x,0,z)) for P in Q] for k in (1,2)])
expected = z**6*(z-1)**6*(15*z**2-24*z+10)/35280
assert factor(M.det()-expected)==0
assert (-24)**2-4*15*10==-24
print("Exact quartic moment determinant and negative discriminant passed.")
