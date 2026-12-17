"""Exact support minima of prime-field output quadrature, not RK tableaux."""
from itertools import combinations
from math import prod


def finite_logarithm(ell):
    inverses = [0] + [pow(k, -1, ell) for k in range(1, ell)]
    return [sum(pow(a, k, ell)*inverses[k] for k in range(1, ell)) % ell
            for a in range(ell)]


def has_moments(nodes, weights, order, modulus):
    return all(sum(w * pow(a, j, modulus) for a, w in zip(nodes, weights))
               % modulus == pow(j+1, -1, modulus) for j in range(order))


def minima(order, ell):
    nodes = range(ell)
    log = finite_logarithm(ell)
    assert has_moments(nodes, log, order, ell)
    d = ell-order
    best, winners = ell+1, set()
    for zeros in combinations(nodes, d):
        scaled = [-log[x]*pow(prod(x-y for y in zeros if y != x), -1, ell)
                  for x in zeros]
        weights = tuple((log[a] + sum(c*prod(a-y for y in zeros if y != x)
                         for x,c in zip(zeros,scaled))) % ell for a in nodes)
        support = sum(w != 0 for w in weights)
        if support < best:
            best, winners = support, set()
        if support == best:
            winners.add(weights)
    assert all(has_moments(nodes,w,order,ell) for w in winners)
    return best, winners


if __name__ == "__main__":
    primes = [11,11,13,13,17,17,17,17,19,19,23,23]
    expected = [(7,2),(8,1),(9,1),(9,1),(11,33),(11,3),
                (12,2),(13,1),(15,1),(15,1),(16,13),(16,1)]
    for order,(ell,out) in enumerate(zip(primes,expected),start=9):
        size,winners = minima(order,ell)
        assert (size,len(winners)) == out
        print(order,ell,size,len(winners))
        if order == 10:
            assert winners == {(6,6,7,5,10,0,0,0,10,5,7)}
            log = finite_logarithm(11)
            assert {sum((w+a)%11 != 0 for w in log) for a in range(11)} == {8,9,11}
        if order == 14:
            log = finite_logarithm(17)
            assert winners == {tuple((log[a]+u+v*a+w*a*a)%17 for a in range(17))
                               for u,v,w in [(0,4,13),(10,1,16),(13,2,15)]}
    nodes = (77,56,2,3,4,8,9,10)
    weights = (94,83,40,82,32,32,82,40)
    assert has_moments(nodes,weights,10,121)
    print("The eight-node 11-adic seed has a checked lift modulo 121.")
