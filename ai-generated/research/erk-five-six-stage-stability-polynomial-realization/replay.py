from functools import cache
from sympy import Integer, Matrix, Poly, Rational, cancel, factor, prod, symbols

x, u, v = symbols("x u v")
q = Rational(1, 2)
c = Matrix([0, 2*u/3, u, v, q, 1])
A = Matrix.zeros(6)
b = Matrix.zeros(6, 1)
indices = (0, 2, 3, 4, 5)
# Quadrature on the five stages other than the second.
for i in indices:
    polynomial = Poly(prod([x-c[j] for j in indices if i != j]), x)
    integral = sum(a/(k[0]+1) for k, a in polynomial.terms())
    b[i] = factor(integral / prod([c[i]-c[j] for j in indices if i != j]))
A[1,0] = c[1]
A[2,1] = 3*u/4
A[3,1] = 3*v**2*(3*u-2*v)/(4*u**2)
A[3,2] = v**2*(v-u)/u**2
A[4,1] = factor(-sum(b[i]*A[i,1]*(1-c[i]) for i in (2,3))/(b[4]*(1-q)))
A[5,1] = factor(-sum(b[i]*A[i,1]*c[i] for i in (2,3,4))/b[5])
A[5,4] = factor(b[4]*(1-q)/b[5])
for i in (4,5):
    # Solve for columns 3 and 4 by exact matches for c and c squared.
    rhs1 = c[i]**2/2-A[i,1]*c[1]-A[i,4]*c[4]
    rhs2 = c[i]**3/3-A[i,1]*c[1]**2-A[i,4]*c[4]**2
    A[i,3] = factor((rhs2-u*rhs1)/(v*(v-u)))
    A[i,2] = factor((rhs1-v*A[i,3])/u)
for i in (2,3,4,5):
    A[i,0] = factor(c[i]-sum(A.row(i)))

one = Matrix.ones(6,1)
assert all(cancel(a)==0 for a in A*one-c)
print('b5 numerator (canonical formula):',factor(3-5*(u+v)+10*u*v))
print('b6 numerator (canonical formula):',factor(Rational(9,2)-5*(u+v)+5*u*v))
print('actual denominator factors:')
for d in sorted({str(factor(a.as_numer_denom()[1])) for a in list(A)+list(b)}):
    print(d)
@cache
def trees(n):
    if n==1:
        return ((),)
    pool=[(j,t) for j in range(1,n) for t in trees(j)]
    def forests(k, rem, prefix=()):
        if rem==0:
            yield prefix
        else:
            for l in range(k,len(pool)):
                size,t=pool[l]
                if size>rem:
                    break
                yield from forests(l,rem-size,prefix+(t,))
    return tuple(forests(0,n-1))
@cache
def size(t): return 1+sum(map(size,t))
@cache
def gamma(t): return size(t)*prod(map(gamma,t))
@cache
def weight(t):
    out=one.copy()
    for sub in t:
        out=out.multiply_elementwise((A*weight(sub)).applyfunc(cancel))
    return out.applyfunc(cancel)
for n in range(1,6):
    for t in trees(n):
        assert cancel(b.dot(weight(t))-Rational(1,gamma(t)))==0, (n,t)
    print(f'order {n}: {len(trees(n))} exact identities')
alpha=factor(b[5]*prod(A[i,i-1] for i in range(1,6)))
assert cancel(alpha-v*(2-5*u)/240)==0
print('alpha =',alpha)
# Exhibit an exact degree-six defect in the family that rules out
# nonlinear order six independently of the linear chain.
star6 = ((),)*5
star_defect = factor(b.dot(weight(star6))-Rational(1,gamma(star6)))
print('star order-six residual:',star_defect)
z = {u:Rational(2,5),v:Rational(3,5)}
assert all(a.subs(z).is_finite for a in list(A)+list(b))
print('alpha=0 tableau:')
print(A.subs(z))
print(b.subs(z).T)
print('alpha=0:',alpha.subs(z))
