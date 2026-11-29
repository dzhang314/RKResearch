"""Independent leaf-graft check and CRT assembly without external dependencies."""
import argparse
import json
from functools import cache
from math import gcd, prod, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRIMES = [457,461,523,547,619,787,811,1249,1277]
LIMITS = {331:32, **dict.fromkeys(PRIMES,9)}
N = 13

@cache
def graft(t):
    result = {tuple(sorted((*t,())))}
    for i,u in enumerate(t):
        for v in graft(u):
            result.add(tuple(sorted((*t[:i],v,*t[i+1:]))))
    return result

def verify(a,b,m):
    assert len(a)==len(b)==N and all(len(row)==N for row in a)
    assert all(0<=x<m for row in [*a,b] for x in row)
    assert all(not any(r[i+1:]) for i,r in enumerate(a))
    assert a[0][0]==0 and gcd(a[1][1],m)==1
    rows = [[(j,x) for j,x in enumerate(r) if x] for r in a]
    for i in range(N):
        assert all(j<=i for j,x in rows[i])
    @cache
    def compute(t):
        sub = [compute(v) for v in t]
        n = 1+sum(v[0] for v in sub)
        gamma = n*prod(v[1] for v in sub)
        phi = [prod(v[2][i] for v in sub)%m for i in range(N)]
        defect = (gamma*sum(x*y for x,y in zip(b,phi,strict=True))-1)%m
        read = [sum(phi[j]*x for j,x in row)%m for row in rows] if n<11 else []
        return n,gamma,read,defect
    level = {()}
    counts = []
    for n in range(1,12):
        counts.append(len(level))
        for t in level:
            k,_,_,defect = compute(t)
            assert (k,defect)==(n,0), (m,n,t,defect)
        if n<11:
            level = {v for u in level for v in graft(u)}
    assert counts==[1,1,2,4,9,20,48,115,286,719,1842]
    clocks = [sum(r)%m for r in a]
    bush = (12*sum(w*pow(x,11,m) for w,x in zip(b,clocks,strict=True))-1)%m
    u = [1]*N
    for _ in range(11):
        u = [sum(u[j]*x for j,x in row)%m for row in rows]
    tall = (factorial(12)*sum(x*y for x,y in zip(b,u,strict=True))-1)%m
    assert gcd(tall,m)==1
    return clocks,bush,tall

def read(p,e):
    if p==331:
        file = HERE.parent/"dirk11-thirteen-331-power-lift"/"tableau-331-power32.json"
    else:
        file = HERE/"literals"/f"p{p}-e{e}.json"
    t = json.loads(file.read_text())
    assert t["prime"]==p and t["exponent"]==e and t["characteristic"]==p**e
    assert t["stages"]==N and t["order"]==11
    return t

def crt(exponents):
    parts = []
    for p,k in sorted(exponents.items()):
        if p not in LIMITS or not 1<=k<=LIMITS[p]:
            raise ValueError(f"Unsupported prime-power factor {p}^{k}")
        parts.append((p**k,read(p,LIMITS[p])))
    if not parts:
        raise ValueError("Need at least one prime-power factor")
    m = prod(q for q,_ in parts)
    idempotents = [(m//q)*pow(m//q,-1,q) for q,_ in parts]
    def entry(get):
        return sum(get(t)*f for (_,t),f in zip(parts,idempotents,strict=True))%m
    a = [[entry(lambda t:t["A"][i][j]) for j in range(N)] for i in range(N)]
    b = [entry(lambda t:t["b"][i]) for i in range(N)]
    clocks,bush,tall = verify(a,b,m)
    return dict(characteristic=m, stages=N, order=11, A=a,b=b,c=clocks,
                bush12_defect=bush,tall12_defect=tall)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--crt",type=Path,help="write a CRT tableau to this path")
    parser.add_argument("factors",type=str,nargs="*",help="factors as prime:exponent")
    args = parser.parse_args()
    if args.crt is not None:
        pairs = [tuple(map(int,s.split(":"))) for s in args.factors]
        powers = dict(pairs)
        if len(powers)!=len(pairs):
            parser.error("each prime must occur once")
        args.crt.write_text(json.dumps(crt(powers),separators=(",",":"))+"\n")
        return
    if args.factors:
        parser.error("factors require --crt")
    for p in PRIMES:
        lo,hi = read(p,1),read(p,LIMITS[p])
        assert [[x%p for x in r] for r in hi["A"]]==lo["A"]
        assert [x%p for x in hi["b"]]==lo["b"]
        for d in (lo,hi):
            clocks,bush,tall = verify(d["A"],d["b"],d["characteristic"])
            assert clocks==d["c"] and clocks[1]==clocks[4]
            assert (bush,tall)==(d["bush12_defect"],d["tall12_defect"])
        print(f"{p}: leaf-graft replay on residue and power {hi['exponent']}; "
              f"highest bush={bush}, tall={tall}")
    mixed = crt(LIMITS)
    assert gcd(mixed["bush12_defect"],mixed["characteristic"])==1277
    print(f"Mixed CRT modulus: {mixed['characteristic']}")
    print("Mixed CRT replay passed; the tall defect is a unit at the full modulus.")

if __name__ == "__main__":
    main()
