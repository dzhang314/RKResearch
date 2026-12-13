"""Verify only 14 remainders from the pinned global triples, over F_47."""
from hashlib import sha256
from pathlib import Path

p = 47
source = Path(__file__).resolve().parent.parent / (
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct"
    "-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt"
)
data = source.read_bytes()
assert sha256(data).hexdigest() == "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
lines = [s.split() for s in data.decode("ascii").splitlines() if s.startswith("TRIPLES ")]
assert len(lines) == 1 and len(lines[0]) == 2
raw = bytes.fromhex(lines[0][1])
assert len(raw) == 324 and all(x < p for x in raw)

def coeff(i, j, k, n):
    return raw[i*108+j*36+k*12+n]

assert all(coeff(0,0,k,n) == 2*coeff(1,0,k,n)%p == 10*coeff(2,0,k,n)%p
           for k in range(3) for n in range(12))

def multiply(x, y):
    uv = [0]*(len(x)+len(y)-1)
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            uv[i+j] = (uv[i+j]+u*v)%p
    return uv

def remainder(x, q):
    assert len(x) == 12 and len(q) == 5 and q[4] == 1
    a = x[:]
    for i in range(11, 3, -1):
        k = a[i]
        for j in range(5):
            a[i-4+j] = (a[i-4+j]-k*q[j])%p
    assert not any(a[4:])
    return tuple(a[:4])

checks = [("Delta",0,0,1)] + [
    (f"{label}{i}",i,j,scale) for j,label in ((1,"U"),(2,"V"))
    for i,scale in enumerate((1,2,10))
]
for r,q in ((0,[10,16,28,7,1]),(2,multiply(multiply([9,1],[14,1]),[45,23,1]))):
    print(f"r={r}, modulus={q}")
    for name,i,j,s in checks:
        xs = [s*sum((r**k)*coeff(i,j,k,n) for k in range(3))%p for n in range(12)]
        rem = remainder(xs,q)
        assert rem == (0,0,0,0), (r,name,rem)
        print(name, rem)
print("VERIFIED all fourteen remainders")
