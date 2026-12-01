from collections import defaultdict

def mul(p, q):
    out = defaultdict(int)
    for (i,j), a in p.items():
        for (k,l), b in q.items():
            out[i+k,j+l] += a*b
    return dict(out)

def sub(p, q):
    return {k: p.get(k, 0)-q.get(k, 0) for k in p.keys()|q.keys()}

# Indices are the exponents of r and s, respectively.
L1 = {(1,0):3, (0,2):-2, (0,1):1}
N1 = {(0,1):3, (1,1):-2, (1,0):1}
L2 = {(0,2):-4, (0,1):5, (1,1):3, (1,0):-3}
N2 = {(2,0):3, (1,1):-4, (1,0):-4, (0,1):6}
rhs = mul({(1,0):-9,(0,0):9},mul({(1,0):1,(0,1):-1},{(1,0):1,(0,1):-1}))
assert all(v == 0 for v in sub(sub(mul(N1,L2),mul(N2,L1)),rhs).values())
print("EXACT: N1*L2 - N2*L1 = -9*(r-1)*(r-s)^2, every coefficient")

# Clearing 12 in (4-2T)/3 - 8(T+4)/12 gives -16(T+1).
assert [4*4-8*4, 4*(-2)-8] == [-16, -16]
print("EXACT: same-clock fifth-grade taps, both coefficients")
