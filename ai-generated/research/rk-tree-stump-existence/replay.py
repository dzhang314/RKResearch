from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, gcd, prod

def trees_through(p):
    trees = [()]
    order = {(): 1}
    for n in range(2, p + 1):
        earlier = tuple(trees)
        for k in range(1, n):
            for children in combinations_with_replacement(earlier, k):
                if sum(order[t] for t in children) == n - 1:
                    order[children] = n
                    trees.append(children)
    return trees, order

def normal(x, q):
    return x % q if q else Fraction(x)

def div(a, b, q):
    return a * pow(b, -1, q) % q if q else Fraction(a, b)

def solve(M, b, q):
    a = [[normal(x, q) for x in row + [rhs]] for row, rhs in zip(M, b)]
    n = len(b)
    for j in range(n):
        i = next(i for i in range(j, n) if a[i][j])
        a[j], a[i] = a[i], a[j]
        a[j] = [div(x, a[j][j], q) for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                scale = a[i][j]
                a[i] = [normal(x - scale*y, q) for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]

def evaluate(A, T, q):
    out = {}
    n = len(A)
    for t in T:
        out[t] = [
            normal(prod(sum(A[i][j]*out[u][j] for j in range(i)) for u in t), q)
            for i in range(n)
        ]
    return out

def independent_row(row, echelon, q):
    r = [normal(x, q) for x in row]
    for j, u in echelon:
        r = [normal(x-r[j]*y, q) for x, y in zip(r, u)]
    pivot = next((j for j, x in enumerate(r) if x), None)
    if pivot is None:
        return False
    echelon.append((pivot, [div(x, r[pivot], q) for x in r]))
    return True

def universal(p, q):
    T, order = trees_through(p)
    A = [[0]]
    for n in range(2, p+1):
        previous = [t for t in T if order[t] < n]
        current = [t for t in T if order[t] <= n]
        vals = evaluate(A, current, q)
        count = len(A)
        echelon = []
        for i in range(count):
            assert independent_row([vals[t][i] for t in current], echelon, q)
        M = [vals[t] for t in previous]
        index = {t:i for i,t in enumerate(previous)}
        taps = []
        for t in current:
            z = [t.count(u) for u in previous]
            row = [prod(z[index[u]] for u in v) for v in current]
            if independent_row(row, echelon, q):
                taps.append(solve(M, z, q))
            if len(echelon) == len(current):
                break
        assert len(echelon) == len(current)
        A = [row + [0]*len(taps) for row in A] + [
            row + [0]*len(taps) for row in taps
        ]
    n = len(T)
    assert len(A) == n and all(not A[i][j] for i in range(n) for j in range(i,n))
    vals = evaluate(A,T,q)
    M = [vals[t] for t in T]
    arbitrary = [normal(i*i - 3*i + 5, q) for i in range(n)]
    b = solve(M, arbitrary, q)
    assert all(normal(sum(x*y for x,y in zip(row,b)),q)==w
               for row,w in zip(M,arbitrary))
    # Also reconstruct every standard output coordinate, using actual trees.
    for k in range(n):
        b = solve(M,[int(i==k) for i in range(n)],q)
        assert all(normal(sum(x*y for x,y in zip(row,b)),q)==int(i==k)
                   for i,row in enumerate(M))
    return n

def ring_cutoff(ell):
    moment = lambda j: Fraction(1) if j == 0 else Fraction(ell**(j-1), 2)
    b = solve([[x**j for x in range(ell)] for j in range(ell)],
              [moment(j) for j in range(ell)],0)
    assert all(gcd(w.denominator,ell)==1 and
               factorial(ell-1)**ell % w.denominator == 0 for w in b)
    assert all(sum(w*x**j for w,x in zip(b,range(ell)))==moment(j) for j in range(ell))
    diff = sum(w*x**ell for w,x in zip(b,range(ell)))-moment(ell)
    assert diff == Fraction(-factorial(ell-1),2)
    assert normal(moment(ell).numerator,ell)==0
    assert div(moment(1).numerator,moment(1).denominator,ell)!=0
    assert all(pow(x,ell,ell)==x for x in range(ell))

for p,q in [(5,0),(6,0),(2,2),(3,3),(5,5),(6,7)]:
    print(f"{'Q' if not q else f'F{q}'}: universal ERK through order {p}, {universal(p,q)} stages.")
for ell in (3,5,7,11,13,17,19,23):
    ring_cutoff(ell)
    print(f"Prime {ell}: first impossible order {ell+1}; exact signed moment mismatch.")
