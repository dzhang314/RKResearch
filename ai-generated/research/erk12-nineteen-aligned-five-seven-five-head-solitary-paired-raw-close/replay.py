from itertools import combinations, permutations

p = 181
roots = [52, 81, 91, 101, 130]

def D(x):
    return (132*x**5-330*x**4+300*x**3-120*x*x+20*x-1) % p

def primitive(a,b,x,k):
    return ((60//(k+3))*x**(k+3) - (60//(k+2))*(a+b)*x**(k+2)
            + (60//(k+1))*a*b*x**(k+1)) % p

def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0])) % p

assert 132 % p and len(set(roots)) == 5
assert all(x not in (0,1) and D(x) == 0 for x in roots)
prod, n = 1, 0
for a,b in combinations([0]+roots,2):
    for x,y in permutations([z for z in roots if z not in (a,b)],2):
        k = [1,2,3]
        d = det([primitive(a,b,x,j) for j in k],
                [primitive(a,b,y,j) for j in k],
                [pow(x,j,p) for j in k])
        assert d
        prod, n = prod*d % p, n+1
assert (n,prod) == (120,76)
print("EXACT: 120 anchored quadratic-room tests, cleared product 76 modulo 181")
