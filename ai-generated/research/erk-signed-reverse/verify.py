"""Verify signed-reverse tableaux using exact integers; enumeration through 16 or full span."""

from argparse import ArgumentParser
import json
from fractions import Fraction
from functools import cache, lru_cache
from math import gcd, lcm, prod
from pathlib import Path


parser=ArgumentParser(description=__doc__)
parser.add_argument("p", type=int, choices=range(11,21))
parser.add_argument("--all", action="store_true", help="exhaustive replay (through order 16)")
parser.add_argument('--rational-grid', action='store_true', help='use the 70-stage rational grid at order 19')
parser.add_argument('--previous', action='store_true', help='check the earlier construction for orders 11–16 or 18–20')
parser.add_argument("--literal", type=Path, help="independent factorial-unit tableau JSON; requires --all or --span, --stages and --witness")
parser.add_argument("--stages", type=int, help="expected number of distinct strict rows in --literal")
parser.add_argument("--witness", type=Path, help="JSON list of [tree, normalized defect] pairs for --literal")
parser.add_argument("--localized-at", type=int, metavar="D",
                    help="allow exactly the specified common denominator of a literal")
parser.add_argument("--span", action="store_true", help="prove all order conditions by exact augmented spans instead of enumeration")
parser.add_argument("--complete-defect", action="store_true",
                    help="compute the exact next-grade defect ideal if the witness list is inconclusive")
args=parser.parse_args()
if args.complete_defect and args.literal is None:
    parser.error("--complete-defect requires --literal")
if args.span and (args.all or not __debug__):
    parser.error("--span requires assertions enabled and cannot be combined with --all")
if args.all and (args.p > 16 or not __debug__):
    parser.error("--all requires assertions enabled and order at most 16")
if args.localized_at is not None and (args.literal is None or args.localized_at <= 0):
    parser.error("--localized-at requires --literal and a positive denominator")
if args.literal is not None:
    if not __debug__:
        parser.error("literal verification requires assertions enabled")
    if args.previous or args.rational_grid or not (args.span or args.all):
        parser.error("--literal requires --span or --all, and no other tableau selection")
    if args.witness is None or args.stages is None or args.stages <= 0:
        parser.error("--literal requires --witness and a positive --stages")
elif args.stages is not None or args.witness is not None:
    parser.error("--witness and --stages require --literal")
p=args.p
assert not args.rational_grid or p==19
assert not args.previous or (p!=17 and not args.rational_grid)
suffix = '-rational' if args.rational_grid else ('-weighted' if p!=17 and not args.previous else '')

def paid_remainder(n):
    n = abs(n)
    for prime in (2, 3, 5, 7, 11, 13, 17, 19):
        if prime > p:
            continue
        while n and n % prime == 0:
            n //= prime
    return n


tableau = args.literal or Path(__file__).with_name(f"tableau-{p}{suffix}.json")
data = json.loads(tableau.read_text())
A = [tuple(map(Fraction, row)) for row in data["A"]]
b = tuple(map(Fraction, data["b"]))
s = (23,26,30,33,40,45,53,60,66,72)[p-11]
if args.literal is not None:
    s = args.stages
elif args.rational_grid:
    s = 70
elif args.previous:
    s = {11:25,12:28,13:33,14:37,15:44,16:50,18:63,19:71,20:78}[p]
assert len(A) == len(b) == s
assert all(len(row) >= i and not any(row[i:]) for i, row in enumerate(A))
assert len({row[:i] + (0,) * (s - i) for i, row in enumerate(A)}) == s
D = lcm(*(v.denominator for row in A for v in row), *(v.denominator for v in b))
if args.localized_at is not None:
    assert D == args.localized_at
else:
    assert args.rational_grid or paid_remainder(D) == 1
if args.literal is not None:
    assert str(D) == data["coefficient_common_denominator"]
    if args.localized_at is not None:
        print(f"checking literal only where {D} is invertible")
    else:
        print(f"common denominator {D}, supported on primes at most {p}")

# Scaling A by D scales the weight vector of a size-n tree by D**(n-1).
scaled_A = [
    tuple((j, int(D * value)) for j, value in enumerate(row) if value)
    for row in A
]
scaled_b = tuple(int(D * value) for value in b)


@cache
def forests(n, lower=(0, ())):
    if n == 0:
        return ((),)
    return tuple(
        (branch,) + tail
        for k in range(max(1, lower[0]), n + 1)
        for branch in trees(k)
        if (k, branch) >= lower
        for tail in forests(n - k, (k, branch))
    )


@cache
def trees(n):
    return forests(n - 1)


@cache
def size(t):
    return 1 + sum(map(size, t))


@cache
def factorial(t):
    return size(t) * prod(map(factorial, t))


def weighted(t):
    branches = tuple(extension(child) for child in t)
    return tuple(prod(branch[i] for branch in branches) for i in range(s))


def dot(row, v):
    return sum(a * v[j] for j, a in row)


def attach(matrix, n, v):
    return tuple(n * dot(row, v) for row in matrix)


# Only child vectors are cached. Bound memory when the last grade is large.
@lru_cache(maxsize=10000)
def extension(t):
    return attach(scaled_A, size(t), weighted(t))


def defect_numerator(t):
    n = size(t)
    return n * sum(a * v for a, v in zip(scaled_b, weighted(t))) - D**n


def exhaustive_counts():
    """Stream every tree's condition without storing the large grades."""
    # u(T) is the product of its child vectors |U| B u(U), with B = DA.
    # Its cleared order condition is |T| (Db)^T u(T) = D^|T|.
    def mul(x, y):
        return tuple(a * b for a, b in zip(x, y, strict=True))

    cut = (p+1)//2
    small = [(n, extension(t)) for n in range(1, cut) for t in trees(n)]
    one = (1,)*s

    def products(weight, first=0):
        if not weight:
            yield one
            return
        # Nondecreasing child IDs enumerate multisets. Keep equal vectors
        # with different IDs; they still represent different trees.
        for j in range(first, len(small)):
            n, branch = small[j]
            if n > weight:
                break
            for tail in products(weight-n, j):
                yield mul(branch, tail)

    # At most one child has order >= cut. Follow it to a bottom root
    # with only small children. Every forest beside this path weighs < cut.
    transpose = [[] for _ in range(s)]
    for i, row in enumerate(scaled_A):
        for j, a in row:
            transpose[j].append((i, a))
    sides = [list(products(w)) for w in range(p-cut)]

    @cache
    def contexts(n, extra):
        """Rows acting on u(T) of order n after adding extra vertices above it."""
        if not extra:
            return [tuple(n * b for b in scaled_b)]
        return [attach(transpose, n, mul(row, side))
                for w in range(extra)
                for row in contexts(n+w+1, extra-w-1)
                for side in sides[w]]

    powers = [D**n for n in range(p+1)]
    counts = [0]*(p+1)
    for n in range(1, p+1):
        limit = p if n >= cut else n
        checks = [(m, tuple((i, a) for i, a in enumerate(row) if a), powers[m])
                  for m in range(n, limit+1) for row in contexts(n, m-n)]
        for v in products(n-1):
            for m, row, target in checks:
                assert dot(row, v) == target, m
                counts[m] += 1
    return tuple(counts[1:])


counts=(1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973,87811,235381)
if args.span:
    from augmented_span import verify_span
    ranks = verify_span(p, scaled_A, scaled_b, D)
    print(f"order {p}, {s} stages: all rooted conditions, augmented ranks {ranks}")
elif args.all:
    checked = exhaustive_counts()
    assert checked == counts[:p]
    print(f"order {p}, {s} stages: all {sum(checked)} rooted conditions")
else:
    tested={t for n in range(1,9) for t in trees(n)}
    for n in range(9,p+1):
        for k in range(1,n):
            t=((),)*(k-1)
            while size(t)<n:
                t=(t,)
            tested.add(t)
            tested.add((((),)*(k-1),)+((),)*(n-k-1))
    assert all(defect_numerator(t)==0 for t in tested)
    print(f"order {p}, {s} stages: {len(tested)} sampled rooted conditions")
def tuple_tree(t):
    return tuple(tuple_tree(branch) for branch in t)


witness = args.witness or Path(__file__).with_name(f"witness-{p}{suffix}.json")
raw_witnesses = json.loads(witness.read_text())
running = scaled_gcd = 0
for raw_tree, raw_value in raw_witnesses:
    t = tuple_tree(raw_tree)
    assert size(t) == p+1
    delta = defect_numerator(t)
    scaled_gcd = gcd(scaled_gcd, delta)
    val = Fraction(delta, D**(p+1))
    assert val == Fraction(raw_value)
    assert args.rational_grid or paid_remainder(val.denominator) == 1
    running = gcd(running, paid_remainder(val.numerator))
if args.complete_defect and running != 1:
    from augmented_span import defect_ideal_from_witness, defect_ideals
    if scaled_gcd:
        ideal = defect_ideal_from_witness(p+1, scaled_A, scaled_b, D, scaled_gcd)
    else:
        ideal = defect_ideals(p+1, scaled_A, scaled_b, D)[-1]
    running = paid_remainder(ideal)
    assert running == 1, f"next-grade ideal ({running}) is not the unit ideal"
    print(f"all next-grade defects generate localized ideal ({running})")
elif args.rational_grid:
    assert running != 0
    print(f"{len(raw_witnesses)} next-order witnesses over Q")
else:
    assert running == 1
    print(f"{len(raw_witnesses)} next-order defects generate the unit ideal")


if args.literal is None and not args.rational_grid and not args.previous:
    def tree_from_word(word):
        t = ()
        for letter in reversed(word):
            t = (t,) if letter == 'A' else t + ((),)
        return t

    if p<=16:
        prefix, scalar = ('CCCA',1) if p==11 else ('CACCA',-72) if p<=14 else ('CACCCA',1)
        terms = [(prefix+'CC',scalar),(prefix+'AC',-2*scalar)]
    else:
        # The four components of the formal-zero child C A C^2 V.
        terms = [('CACCACCACC',136080), ('CACCACCAAC',-272160),
                 ('CACCACCCCC',204120), ('CACCCCCCCC',-34020)]
        if p==18:
            terms = [('CCC'+word[4:],coeff) for word,coeff in terms]
    leaves = {11:4,12:4,13:5,14:6,15:6,16:7,17:6,18:8,19:8,20:9}[p]
    grafts = [((tree_from_word(word),) + ((),)*leaves, coeff) for word, coeff in terms]
    assert all(size(t) == p+1 for t, _ in grafts)
    assert sum(Fraction(a, factorial(t)) for t, a in grafts) == 0
    assert sum(Fraction(a, factorial(t))*defect_numerator(t) for t, a in grafts) == D**(p+1)
    print(f"Order-{p+1} graft combination: exact raw defect 1.")
