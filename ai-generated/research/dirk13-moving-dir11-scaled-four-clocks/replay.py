"""Exact Cramer and real-clock certificates for common scaling. SymPy only."""
import sympy as s

a, X = s.symbols("a X")
f = [0,-720,12600,-67200,151200,-151200,55440]
S = [0,720,-15120,100800,-302400,453600,-332640,95040]
def row(cs,k):
    return [sum(s.Rational(c,i+k+j+1)*a**(len(cs)-1-i)
                for i,c in enumerate(cs)) for j in range(5)]
def d(M):
    return s.Poly(M.det(method="domain-ge"),a)
M = s.Matrix([row(f,k) for k in range(3)]+[row(S,k) for k in range(2)])
Q = s.Poly(3146*a**6-10296*a**5+14157*a**4-10472*a**3+4410*a**2-1008*a+98,a)
assert d(M).as_expr()*1853648349225380086579200 == s.expand(a**6*(a-1)**9*Q.as_expr()*55440**3*95040**2)
J4monic = s.jacobi(4,1,1,2*X-1)
J4monic /= s.Poly(J4monic,X).LC()
S4 = X*(X-1)*J4monic
assert s.expand(5*S4 - 22*sum(c*X**j for j,c in enumerate(S))/95040
                - 22*(1-X)*sum(c*X**j for j,c in enumerate(f))/55440) == 0
B = M[:4,:4]
D = d(B)
n = []
for j in range(4):
    C = B.copy()
    C[:,j] = -M[:4,4]
    n.append(d(C))
def mod(p):
    return s.Poly.from_list([int(c.p)*pow(int(c.q),-1,101)%101
                             for c in p.all_coeffs()],a,modulus=101)
def asc(p):
    return tuple(int(z)%101 for z in reversed(p.all_coeffs()))
for p,v in [(D,(45,73,59,77,4,16)),
            (d(M[:4,1:5]),(92,26,21,38,95,45)),
            (D+sum(n),(35,93,85,34,54,56))]:
    R = mod(p.rem(Q))
    assert asc(R) == v and s.gcd(mod(Q),R).degree() == 0
    print("mod 101:",v,"gcd one")
# Independent exact real isolation of the scale and then interval sign change
# of every quartic clock, evaluating its division-free Cramer numerator.
R = s.Rational
scale = [(R(4102606222345124878872342,10**25), R(4102606222345124878872343,10**25)),
         (R(6726521340238177847966319,10**25), R(6726521340238177847966320,10**25))]
clocks = [[(529,530),(711,712),(872,873),(974,975)],
          [(-1413,-1412),(756,757),(887,888),(977,978)]]
def times(A,B):
    z=[x*y for x in A for y in B]
    return min(z),max(z)
def value(p,box):
    lo=hi=0
    for z in p.all_coeffs():
        lo,hi=times((lo,hi),box)
        lo+=z
        hi+=z
    return lo,hi
def sign(A):
    return 1 if A[0]>0 else -1 if A[1]<0 else 0
assert Q.count_roots(-s.oo,s.oo)==2
for box, clocks_i in zip(scale, clocks):
    assert Q.count_roots(*box)==1
    assert sign(value(D,box))
    for l,h in clocks_i:
        z=[]
        for y in (R(l,1000),R(h,1000)):
            z.append(sign(value(D*y**4+sum(n[j]*y**j for j in range(4)),box)))
        assert z[0]*z[1]==-1,(box,(l,h),z)
    print("scale box",box,"four separated real clock boxes /1000:",clocks_i)
