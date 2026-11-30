from fractions import Fraction as Q

def det3(rows):
    (a,b,c),(d,e,f),(g,h,i) = rows
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

# Degree in each of the two variables is at most 8; a 9x9 grid is exact.
for a in map(Q, range(-4,5)):
    for r in map(Q, range(-4,5)):
        F = -5*a*a+4*a*r+3*a-2*r
        D = -6*a*a+5*a*r+4*a-3*r
        rows = [(j+2-(j+3)*a, (j+2)*(j+3)*(1-a),
                 r**(j+2)*((j+2)*r-(j+3)*a)) for j in range(4)]
        assert det3(rows[:3]) == 12*r**2*(a-1)*(r-1)**2*F
        assert det3(rows[1:]) == 20*r**3*(a-1)*(r-1)**2*D
        assert (5*a-3)*F-(4*a-2)*D == -a*(a-1)**2
        assert r**2*(2*r-3)-r**3*(3*r-4) == -3*r**2*(r-1)**2
print("Exact two successive minors, linear elimination, and a=1 specialization passed.")

