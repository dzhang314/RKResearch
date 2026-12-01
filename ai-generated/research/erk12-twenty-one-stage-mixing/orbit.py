"""Independent exact observability, stage rank and supported compression audit."""
from argparse import ArgumentParser
from functools import cache
from math import prod
from pathlib import Path
from literal import N, PLACES, TRACE_SHA, certify_base, load, oriented, split

# All indices in this checker are zero based; row 21 in a joint minor is b.
GROUPS = [(0,16,17),(1,3),(2,),(4,6,7,20),(5,8),(9,),(10,19),(11,18),
          (12,),(13,),(14,15)]
JOINT_ROWS = [(1,17,18),(2,4),(3,),(5,7,8,21),(6,9),(10,),(11,20),(12,19),
              (13,),(14,),(15,16)]
JOINT_VALUES = [
    (118,4,57,99,50,10,8,55,34,43,19),
    (49,4,57,99,50,10,9,21,68,43,19),
    (116,4,81,52,118,74,24,69,65,128,20),
    (94,4,81,52,118,74,133,12,6,128,20)]
WORDS = [
    "", "A", "AA", "AC", "AAA", "AAC", "AAAA", "AAAC", "AAAAA", "AAAAC",
    "AAACA", "AAAAAA", "AAAAAC", "AAAACA", "AAAACC", "AAACAA", "AAAAAAA",
    "AAAAAAAA", "AAAAAAAC", "AAAAAAAAA", "AAAAAAAAAA"]
OBS_VALUES = [93,8,115,24]
ALIASES = [[9,0],[10,7],[17,16],[18,0],[19,0],[20,13],[21,12],[22,7]]

@cache
def graft(t):
    U = {tuple(sorted(t+((),)))}
    for i,u in enumerate(t):
        U.update(tuple(sorted(t[:i]+(v,)+t[i+1:])) for v in graft(u))
    return U

def extend(pivot, r, p):
    r = list(r)
    for j in range(len(r)):
        if not r[j]:
            continue
        if j not in pivot:
            pivot[j] = [a*pow(r[j],-1,p)%p for a in r]
            return True
        r = [(a-r[j]*b)%p for a,b in zip(r,pivot[j], strict=True)]
    return False

def det(rows, p):
    M = [list(r) for r in rows]
    assert all(len(r) == len(M) for r in M)
    assert all(0 <= v < p for row in M for v in row)
    ans = 1
    for j in range(len(M)):
        hit = next((k for k in range(j,len(M)) if M[k][j]), None)
        if hit is None:
            return 0
        if hit != j:
            M[j],M[hit] = M[hit],M[j]
            ans = -ans
        u = M[j][j]
        ans = ans*u % p
        iv = pow(u,-1,p)
        for i in range(j+1,len(M)):
            r = M[i][j]*iv % p
            M[i] = [(a-r*b)%p for a,b in zip(M[i],M[j],strict=True)]
    return ans

def exact_clock_groups(data):
    # Equality of reduced representatives is stronger than numerical proximity.
    by_clock = {}
    assert len(data["c"]) == N
    for i,c in enumerate(data["c"]):
        by_clock.setdefault(tuple(tuple(a) for a in c),[]).append(i)
    assert list(map(tuple,by_clock.values())) == GROUPS

def at_place(data, basis, slot):
    p,v,s = PLACES[slot]
    at = split(data,p,v,s)
    assert [len(r) for r in data["A"]] == list(range(N))
    A = [[at(a) for a in r]+[0]*(N-i) for i,r in enumerate(data["A"])]
    c,b = [[at(a) for a in data[key]] for key in ("c","b")]
    assert [sum(r)%p for r in A] == c
    assert len(set(c)) == len(GROUPS)
    M = A+[b]
    jv = tuple(det([[M[i][j] for j in js] for i in ir],p)
               for js,ir in zip(GROUPS,JOINT_ROWS,strict=True))
    assert jv == JOINT_VALUES[slot]
    @cache
    def word(w):
        if not w:
            return b
        z = word(w[:-1])
        if w[-1] == "C":
            return [a*x%p for a,x in zip(z,c,strict=True)]
        return [sum(a*r[j] for a,r in zip(z,A,strict=True))%p for j in range(N)]
    ov = det([word(w) for w in WORDS],p)
    assert ov == OBS_VALUES[slot]
    @cache
    def phi(t):
        return ([prod(z)%p for z in zip(*(adv(u) for u in t),strict=True)]
                if t else [1]*N)
    @cache
    def adv(t):
        return [sum(a*b for a,b in zip(r,phi(t),strict=True))%p for r in A]
    if basis is None:
        piv = {}
        basis = []
        T = {()}
        census = []
        for n in range(1,12):
            census.append(len(T))
            for t in sorted(T):
                if extend(piv,phi(t),p):
                    basis.append(t)
            if n<11:
                T = set().union(*(graft(t) for t in T))
        assert census == [1,1,2,4,9,20,48,115,286,719,1842]
    assert len(basis) == N
    sv = det([phi(t) for t in basis],p)
    assert sv
    print(f"{p},{v},{s}: stage V11={sv}; joint blocks={jv}; observability={ov}")
    return basis

def interval_audit(data, trace):
    from flint import arb, fmpq as Q
    at,v,s,t = oriented(data)
    A = [[at(e) for e in row] for row in trace["reverse"]]
    w = [at(e) for e in trace["reverse_b"]]
    DF = [[at(e) for e in row] for row in trace["forward_decoder"]]
    assert [len(r) for r in A] == list(range(20))
    assert [len(r) for r in DF] == [9]*5
    y = [sum(r,arb(0)) for r in A]
    r = (1+v)/2
    for j in range(12,18):
        x = 1-y[j]
        assert 0 < x < 1
        assert all(not (x-z).contains(0) for z in (Q(1,3),Q(1,2),Q(2,3)))
    sig = lambda x: x*(x-1)*(x-Q(1,2))*(x-r)
    # Bounds are outward, at the certified oriented real root.
    edges = [(12,5,-31705,-31703),(5,4,-3954,-3952),(4,3,50836,50838),
             (3,2,69689,69693),(2,1,12751,12754),(1,0,92220,92224)]
    for i,j,lo,hi in edges:
        assert Q(lo,100000) < A[i][j] < Q(hi,100000)
    for j,lo,hi in [(3,-37038,-37037),(4,-13145,-13143)]:
        action = sum((A[12+j][12+i]*sig(y[12+i]) for i in range(j)),arb(0))
        assert Q(lo,10**6) < action < Q(hi,10**6)
    first_scalar = sum((row[-1]*r**(k+1)/(k+1) for k,row in enumerate(DF)),arb(0))
    assert Q(13788,100000) < first_scalar < Q(13789,100000)
    assert all(a > 0 for a in w[12:])
    assert data["aliases"] == ALIASES
    print("Oriented six old edges, two invariant later scalar actions, first scalar head tap, all eight positive scalar masses.")

def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("literal",type=Path)
    ap.add_argument("trace",type=Path)
    args = ap.parse_args()
    data = load(args.literal)
    trace = load(args.trace,TRACE_SHA)
    certify_base(data)
    exact_clock_groups(data)
    basis = None
    for j in range(len(PLACES)):
        basis = at_place(data,basis,j)
    interval_audit(data,trace)

if __name__ == "__main__":
    main()
