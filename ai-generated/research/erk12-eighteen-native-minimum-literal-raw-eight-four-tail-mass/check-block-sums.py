from itertools import product
from sympy import expand, symbols

u, v, x, y, dr, dq, dp, e, f, tap = symbols("u v x y dr dq dp e f tap")
H = {1: 2*e*v*dp-u**2*dq, 2: -v**2*dp}
G = {0: f*H[1]+tap*H[2], 1: e*H[2], 2: 0}
J = {0: 3*(f*u**2*dq+tap*v**2*dp)-x**3*dr,
     1: 3*e*v**2*dp-u**3*dq, 2: -v**3*dp}
K = {0: f*G[1]+tap*G[2], 1: e*G[2], 2: 0}
clocks = {0: x, 1: u, 2: v}
weights = {0: dr, 1: dq, 2: dp}

def block_sum(xs, inds):
    return sum(xs[i] for i in inds)

def eq(a, b, inds):
    shared = {clocks[i]: y for i in inds}
    assert expand((a-b).subs(shared, simultaneous=True)) == 0, (a, b, inds)

first = second = 0
for q, p in product((0, 1), repeat=2):
    a = [i for i, bit in [(1, q), (2, p)] if bit]
    if a:
        B = block_sum(weights, a)
        eq(block_sum(G, a), q*e*H[2], a)
        eq(block_sum(H, a), 2*q*e*v*dp-y**2*B, a)
        first += 1
    a = [0] + a
    B = block_sum(weights, a)
    M = f*u**2*dq+tap*v**2*dp+q*e*v**2*dp
    eq(block_sum(G, a)+M, 2*f*e*v*dp, a)
    eq(block_sum(J, a)-3*M, -y**3*B, a)
    eq(block_sum(K, a), f*e*H[2], a)
    second += 1
print(f"exact block identities: {first} terminal-pair masks, {second} fourth-last masks")
