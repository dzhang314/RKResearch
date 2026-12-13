from functools import reduce
from hashlib import sha256
from math import gcd
from pathlib import Path

from flint import nmod_poly

base = Path(__file__).resolve().parent.parent
bound = base / 'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-on-filled-reverse-degree-two-three'
model = base / 'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'
rational = base / 'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-complete'

def verified(path, digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest, path
    return data

verified(bound / 'SHA256SUMS', '86ccc8a9bba4575eefc7b5009bf37630dd996ea10a26933125479c998e92d002')
verified(model / 'SHA256SUMS', '7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9')
verified(rational / 'SHA256SUMS', 'fe09816119c26946a192d23525004551344e4bbf272b4f3c579482813770f363')
src = verified(model / 'replay.py', '60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3').decode()
fence = '\nfac=G.factor()'
assert src.count(fence) == 1
head = src.split(fence, 1)[0]
assert head.rstrip().endswith('G=sqs[0].n.gcd(sqs[1].n)')
env = {'__file__': str(model / 'replay.py')}
exec(compile(head, str(model / 'replay.py') + ' [exact G prefix]', 'exec'), env)
G, t = env['G'], env['t0']
assert tuple(G.degrees()) == (127, 36)
F = G // t
assert t*F == G and tuple(F.degrees()) == (126, 36)
raw = F.to_dict()
den = reduce(gcd, (int(v) for v in raw.values()), 0)
assert den > 0 and len(raw) <= 127*37
p, fixed = 47, 12
assert 4*fixed % p == 1
u = 2*fixed % p
assert (132*u**5-330*u**4+300*u**3-120*u*u+20*u-1) % p == 0
coeffs = [0]*37
seen_unit = False
for (i, j), c in raw.items():
    i,j = int(i),int(j)
    assert 0 <= i <= 126 and 0 <= j <= 36 and int(c) % den == 0
    z = int(c)//den % p
    seen_unit |= z != 0
    coeffs[j] = (coeffs[j]+z*pow(fixed,int(i),p)) % p
assert seen_unit

def poly(a):
    return nmod_poly(a,p)

def cs(f):
    return tuple(int(f[i]) for i in range(f.degree()+1))

f = poly(coeffs)
print('canonical F bidegree',tuple(F.degrees()),'terms',len(raw),flush=True)
print('fixed t=12 specialization in r',f.degree(),cs(f),flush=True)
if f.degree() < 0:
    print('OPEN identically zero specialization; no finite support conclusion',flush=True)
    raise SystemExit(0)

R = poly([0,1])

def smallpow(a, n, b):
    out = poly([1])
    while n:
        if n & 1:
            out = (out*a) % b
        a = (a*a) % b
        n >>= 1
    return out

def prove_irreducible(h):
    n = h.degree()
    assert n >= 1 and int(h[n]) == 1
    pp = {j for j in range(2,n+1) if n % j == 0 and all(j % k for k in range(2,j))}
    xx = R % h
    a = xx
    for i in range(1,n+1):
        a = smallpow(a,p,h)
        if i in {n//j for j in pp}:
            assert (a-xx).gcd(h).degree() == 0
    assert a == xx

lead, facs = f.factor()
back = poly([int(lead)])
possible = []
for h, e in sorted(facs, key=lambda v: (v[0].degree(), cs(v[0]))):
    e = int(e)
    assert e >= 1
    prove_irreducible(h)
    back *= h**e
    d = h.degree()
    if d == 1:
        why = 'rational affine ledger'
    elif d % 2 == 0:
        why = 'even degree incompatible with odd residue field'
    else:
        why = 'necessary support only'
        possible.append((cs(h),e))
    print('irreducible r factor',d,e,cs(h),why,flush=True)
assert back == f
if possible:
    print('OPEN surviving odd nonrational support',tuple(possible),flush=True)
else:
    print('EXCLUDED odd on-filled affine fixed-scale support under paid regular guards',flush=True)
