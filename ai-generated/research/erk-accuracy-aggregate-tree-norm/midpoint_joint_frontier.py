"""Exhaustive exact joint Pareto frontier (width, b L1, principal norm)."""
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from math import prod, factorial
from pathlib import Path
import json, gzip
from midpoint_grid import grids, weights, bnorm


def skyline(rows):
    """Rows = (cost, norm, product, grid).
    Sort by increasing cost, norm, decreasing product. Keep the
    prefix maximum product as a function of the norm threshold.
    """
    keys, values, out = [], [], []
    for cost, b, p, js in sorted(rows, key=lambda r:(r[0],r[1],-r[2])):
        i = bisect_right(keys,b)-1
        if i>=0 and values[i]>=p:
            continue
        out.append((cost,b,p,js))
        i = bisect_left(keys,b)
        j = bisect_right(values,p,lo=i)
        keys[i:j] = [b]
        values[i:j] = [p]
        assert i==0 or values[i-1]<p
        assert i+1==len(values) or p<values[i+1]
    return out


def verify_by_cost(rows, front):
    # Independently sweep norm (rather than cost), with a prefix-max
    # Fenwick tree of integer costs. The same objective points must survive.
    size=max(r[0] for r in rows)+1
    bit=[0]*(size+1)
    kept=set()
    for cost,b,p,js in sorted(rows,key=lambda r:(r[1],r[0],-r[2])):
        i=cost+1;best=0
        while i:
            best=max(best,bit[i]);i-=i&-i
        if best>=p:continue
        kept.add((cost,b,p))
        i=cost+1
        while i<=size:
            bit[i]=max(bit[i],p);i+=i&-i
    assert kept=={r[:3] for r in front}

def exact_frontier(p):
    m=p//2
    limit=p*(p-1)//4
    rows=[(sum(js),bnorm(js,weights(js)),prod(js),js) for js in grids(m,limit)]
    front=skyline(rows)
    verify_by_cost(rows,front)
    # Separate brute-force verification for manageable sizes.
    if len(rows)<5000:
        def dominates(a,b):
            return a[0]<=b[0] and a[1]<=b[1] and a[2]>=b[2] and a[:3]!=b[:3]
        assert all(not any(dominates(a,b) for a in rows) for b in front)
        assert all(any(a[:3]==b[:3] or dominates(a,b) for a in front) for b in rows)
    return dict(candidates=len(rows),frontier=[
        dict(stages=1+2*c,b_l1=str(n),principal_ratio=str(Q(factorial(m),v)**2),j=list(js))
        for c,n,v,js in front])


def main():
    out={}
    for p in (12,16,20):
        data=exact_frontier(p)
        out[str(p)]=data
        print(p,data['candidates'],len(data['frontier']),flush=True)
    Path(__file__).with_name('midpoint-joint-frontier.json.gz').write_bytes(
        gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))

if __name__=='__main__':main()
