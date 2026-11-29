"""Reconstruct selected split K3 witnesses, then lift with two tied clocks."""
import argparse
import importlib.util
import json
import subprocess
import sys
from math import gcd, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
BUILDER = HERE.parent / "dirk11-thirteen-f331-k3" / "build.py"
spec = importlib.util.spec_from_file_location(
    "base_lift", HERE.parent / "dirk11-thirteen-331-power-lift" / "lift.py")
base_lift = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base_lift)
TREES, FACT, COUNTS = base_lift.catalogue()
N = 13

def evaluate(a, b, m):
    sparse = [[(j, x) for j, x in enumerate(row) if x] for row in a]
    nzw = [(i, x) for i, x in enumerate(b) if x]
    acts = []
    for children, g in zip(TREES, FACT, strict=True):
        u = [prod(acts[j][i] for j in children) % m for i in range(N)]
        yield (g*sum(z*u[i] for i,z in nzw)-1) % m
        acts.append([sum(z*u[j] for j,z in row) % m for row in sparse])
    yield (sum(a[1])-sum(a[4])) % m

def make_lift(a0, b0, p, k, extra):
    a_pos = sorted({(i,j) for i in range(N) for j in range(N) if a0[i][j]} | set(extra))
    b_pos = [i for i,w in enumerate(b0) if w]
    x0 = [a0[i][j] for i,j in a_pos]+[b0[i] for i in b_pos]
    def unpack(x):
        a, b = [[0]*N for _ in range(N)], [0]*N
        for (i,j), y in zip(a_pos, x[:len(a_pos)], strict=True):
            a[i][j] = y
        for i,y in zip(b_pos,x[len(a_pos):],strict=True):
            b[i] = y
        return a,b
    def residual(x, m):
        return list(evaluate(*unpack(x), m))
    assert not any(residual(x0, p))
    r0 = residual(x0, p*p)
    columns = []
    for j in range(len(x0)):
        x = x0.copy()
        x[j] += p
        diff = [(u-v)%(p*p) for u,v in zip(residual(x,p*p),r0,strict=True)]
        assert all(y%p==0 for y in diff)
        columns.append([y//p for y in diff])
    jac = list(map(list,zip(*columns,strict=True)))
    # Carry out full elimination on the first digit's augmented column as
    # well. This detects the incompatible prescribed zero at 811 explicitly.
    basis = {}
    pivots = []
    compatible = True
    for i, row in enumerate(jac):
        row = row + [(-r0[i]//p)%p]
        for j in sorted(basis):
            if row[j]:
                row = [(a-row[j]*b)%p for a,b in zip(row,basis[j],strict=True)]
        j = next((j for j,z in enumerate(row[:-1]) if z), None)
        if j is None:
            compatible &= (row[-1] == 0)
        else:
            basis[j] = [z*pow(row[j],-1,p)%p for z in row]
            pivots.append(i)
    if not compatible:
        return None
    assert len(basis) == len(x0) == 87
    assert len(pivots)==87 and pivots[-1] == len(TREES)  # tie used to fix the free clock
    base_lift.P = p
    inverse = base_lift.inverse([jac[i] for i in pivots])
    x, m = x0, p
    for e in range(2,k+1):
        nxt = m*p
        v = residual(x,nxt)
        assert all(u%m==0 for u in v)
        rhs = [(-v[i]//m)%p for i in pivots]
        digits = [sum(u*w for u,w in zip(row,rhs,strict=True))%p for row in inverse]
        x = [y+m*z for y,z in zip(x,digits,strict=True)]
        assert not any(residual(x,nxt)), (p,e)
        m = nxt
    return unpack(x), [i+1 for i in pivots]

def pack(a,b,p,k,pivots):
    m = p**k
    c = [sum(row)%m for row in a]
    assert c[1]==c[4] and a[0][0]==0 and gcd(a[1][1],m)==1
    assert all(not any(row[i+1:]) for i,row in enumerate(a))
    tall = [1]*N
    for _ in range(11):
        tall = [sum(x*y for x,y in zip(row,tall,strict=True))%m for row in a]
    return dict(prime=p, exponent=k, characteristic=m, stages=N, order=11,
                A=a,b=b,c=c, bush12_defect=(12*sum(w*pow(x,11,m) for w,x in zip(b,c))-1)%m,
                tall12_defect=(prod(range(1,13))*sum(w*x for w,x in zip(b,tall))-1)%m,
                pivot_equations_1_based=pivots)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,default=HERE/"literals")
    parser.add_argument("--prime",type=int)
    parser.add_argument("--exponent",type=int,default=9)
    args = parser.parse_args()
    assert args.exponent >= 2
    args.output.mkdir(parents=True,exist_ok=True)
    places = json.loads((HERE/"places.json").read_text())
    for p,z,a,p0,r,s,tau,old,x,y,bd,td,expected in places:
        if args.prime is not None and args.prime != p:
            continue
        scratch = args.output/f".raw-{p}.json"
        try:
            receipt = subprocess.check_output([sys.executable,"-B",str(BUILDER),
                "--tuple",*[str(v) for v in (p,z,a,p0,r,s)],
                "--select",*[str(v) for v in (*old,1,x,tau)],
                "--output",str(scratch)],text=True)
            assert f"{tuple(old)} 1 {x} {y} " in receipt
            seed = json.loads(scratch.read_text())
        finally:
            scratch.unlink(missing_ok=True)
        a0,b0 = seed["A"],seed["b"]
        extra = [(12,5)] if p==811 else []
        if p==811:
            assert a0[12][5]==0 and make_lift(a0,b0,p,2,[]) is None
        high,pivots = make_lift(a0,b0,p,args.exponent,extra)
        low = pack(a0,b0,p,1,pivots)
        assert low["c"]==seed["c"] and (low["bush12_defect"],low["tall12_defect"])==(bd,td)
        highest = pack(*high,p,args.exponent,pivots)
        if p==811:
            assert highest["A"][12][5]%(p*p)==459*p
        defect_name = "bush" if bd else "tall"
        defect = highest[defect_name+"12_defect"]
        assert defect%p == (bd or td)
        if args.exponent>=9:
            assert defect%(p**9) == expected
        for v in (low,highest):
            out = args.output/f"p{p}-e{v['exponent']}.json"
            out.write_text(json.dumps(v,separators=(",",":"))+"\n")
        print(f"{p}^{args.exponent}: rank {len(pivots)}, {len(TREES)} rooted conditions per digit,"
              f" clocks 2 and 5 tied, unit {defect_name} defect {defect}",flush=True)

if __name__ == "__main__":
    main()
