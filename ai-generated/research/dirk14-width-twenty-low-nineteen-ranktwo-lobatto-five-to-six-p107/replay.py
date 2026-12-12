#!/usr/bin/env python3
from hashlib import sha256
from math import comb
from pathlib import Path
import sys

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

PINS = {
    "dirk14-width-twenty-low-nineteen-ranktwo-five-to-six-p19":
      "0501141abe37e2457c209899d03e2963156d3f445e9b5ca3b16cbfa2e70b1207",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm":
      "b0f149426965e78bd56daa3d39c60937237b21c5a8ff8a37fbe5db6c00f361c5",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-fourth-prefix-moments":
      "57599b54c3f6c940291a714e01f1cd725743e7c1f4df2947917ad2ba2ef7fd6f",
}
p = 107

def key(x):
    return tuple(int(c) for c in x.to_list())

def main():
    assert len(sys.argv) == 2
    root = Path(sys.argv[1])
    for dirname, expected in PINS.items():
        actual = sha256((root/dirname/"SHA256SUMS").read_bytes()).hexdigest()
        assert actual == expected, dirname
    legendre = [(-1)**(7+j)*comb(7,j)*comb(7+j,j) for j in range(8)]
    derivative = [j*legendre[j] for j in range(1,8)]
    assert derivative[-1] == 24024 and derivative[-1]%p != 0
    assert derivative[0] == 56 and sum(derivative) == 56
    P = fmpz_mod_poly_ctx(p)
    f0 = P(derivative)
    fac0 = f0.factor()[1]
    assert f0.degree() == 6 and all(m == 1 for _,m in fac0)
    assert sorted(q.degree() for q,_ in fac0) == [1,1,1,1,2]
    F = fq_default_ctx(p,2,var="z",fq_type="FQ_NMOD")
    R = fq_default_poly_ctx(F)
    f = R(derivative)
    lc,fac = f.factor()
    assert len(fac) == 6 and all(q.degree() == m == 1 for q,m in fac)
    roots = sorted((-q[0]/q[1] for q,_ in fac), key=key)
    assert len(set(map(key,roots))) == 6 and all(r != 0 and r != 1 for r in roots)
    rec = R([lc])
    for r in roots:
        rec *= R([-r,1])
    assert rec == f
    assert all(r**(p*p) == r for r in roots)
    zeros, roles = [], 0
    for j,e in enumerate(roots):
        factored = R([0,1])
        for k,s in enumerate(roots):
            if k != j:
                factored *= R([-s,1])
        assert factored.degree() == 6
        q = [None]*6
        q[-1] = F(derivative[-1])
        for k in range(4,-1,-1):
            q[k] = F(derivative[k+1]) + e*q[k+1]
        assert F(derivative[0]) + e*q[0] == 0
        assert R([0]+q) == lc*factored
        for i,r in enumerate(roots):
            if i == j:
                continue
            primary = sum(factored[k]*r**(k+1)*pow(k+1,-1,p) for k in range(7))
            alt = F(0)
            for k in range(5,-1,-1):
                alt = alt*r + q[k]*pow(k+2,-1,p)
            alt *= r*r
            assert alt == lc*primary
            roles += 1
            if primary == 0:
                zeros.append((i,j))
    assert roles == 30
    print("p=107, L7' split degrees 1,1,1,1,2; absolute degree 2")
    print("six interior-root reductions:",[key(r) for r in roots])
    print("roles=30, independent primitive evaluations agree")
    print("zero (endpoint,omitted) roles:",sorted(zeros))

if __name__ == "__main__":
    main()
