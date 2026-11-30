"""Fixed quartic contact, with its reflected incarnations."""
from itertools import combinations
from math import prod, isqrt

D = (1, -27, 225, -825, 1485, -1287, 429)

def ev(f, x, p):
    y = 0
    for a in reversed(f):
        y = (x*y+a) % p
    return y

def product_of_roots(roots, p):
    f = [1]
    for a in roots:
        y = [0] * (len(f)+1)
        for j,q in enumerate(f):
            y[j] = (y[j]-a*q) % p
            y[j+1] = (y[j+1]+q) % p
        f = y
    return f

def J(f, x, k, p):
    return sum(a*pow(x,j+k+1,p)*pow(j+k+1,-1,p) for j,a in enumerate(f)) % p

def main():
    for p, receipt in ((1237,1036),(1361,1195)):
        assert all(p%i for i in range(2,isqrt(p)+1))
        r = tuple(x for x in range(p) if not ev(D,x,p))
        assert len(r)==6 and 0 not in r and 1 not in r
        assert tuple(D[-1]*z%p for z in product_of_roots(r,p)) == tuple(z%p for z in D)
        assert {(1-x)%p for x in r} == set(r)
        contacts = {}
        for roots in combinations(r,4):
            P = product_of_roots(roots,p)
            for a in set(r)-set(roots):
                v = (J(P,a,2,p)-a*J(P,a,1,p))%p
                assert v
                contacts[roots,a] = v
                Q = product_of_roots((*roots,a),p)
                assert v == J(Q,a,1,p)
        assert len(contacts)==30 and prod(contacts.values())%p == receipt
        for (roots,a), v in contacts.items():
            F = product_of_roots((*roots,1,a),p)
            rev = (J(F,1,0,p)-J(F,a,0,p))%p
            assert rev == contacts[tuple(sorted((1-x)%p for x in roots)),(1-a)%p]
        print(f"split {p}: 30 nonzero forward and reflected quartic contacts; product {receipt}")
if __name__=="__main__":
    main()
