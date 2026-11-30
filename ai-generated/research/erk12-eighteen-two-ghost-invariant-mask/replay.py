from fractions import Fraction as Q

basis = [[1], [-2, 3], [3, -12, 10]]
gram = [[sum(Q(a*b, i+j+2) for i, a in enumerate(p)
                            for j, b in enumerate(q))
         for q in basis] for p in basis]
assert gram == [[Q(1, 2), 0, 0], [0, Q(1, 4), 0], [0, 0, Q(1, 6)]]

def det3(u):
    (a, b, c), (d, e, f), (g, h, i) = u
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

# Difference degree at most six; seven exact evaluations suffice.
for a in map(Q, range(-3, 4)):
    quartic = 150*a**4-420*a**3+435*a**2-200*a+36
    z = 10*a-7
    m = [[a**(j+2)/(j+2) for j in range(3)],
         [Q(1, j+3)-a/(j+2) for j in range(3)],
         [Q(1, j+4)-a/(j+3) for j in range(3)]]
    assert 43200*det3(m) == a*a*quartic
    assert 1800*quartic == 27*(z*z-5)**2 + 2*(9*z-13)**2 + 976

# Check both standard reverse calibrating moments, then the masked primitive.
# The parameter a=1 follows from homogeneity for every real a.
P = [Q(3, 10), Q(-6, 5), Q(1)]
assert sum(p/(i+2) for i, p in enumerate(P)) == 0
assert sum(p/(i+3) for i, p in enumerate(P)) == 0
for x in map(Q, range(-3, 4)):
    got = sum(p*(x**(i+3)/(i+3)-x**(i+2)/(i+2))
              for i, p in enumerate(P))
    assert got == x*x*(x-1)**2*(4*x-3)/20

D = [-1, 20, -120, 300, -330, 132]
assert [sum(d*p**i*q**(5-i) for i, d in enumerate(D))
        for p, q in [(3, 4), (4, 3)]] == [-28, 8925]

print("Exact weighted quadratic Gram, causal-end determinant and SOS, and reverse calibration passed.")
