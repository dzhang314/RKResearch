#!/usr/bin/env python3
"""One fixed F_19 third-proper pole norm, no root enumeration."""

from hashlib import sha256
from itertools import permutations
import json
from math import comb
from pathlib import Path
import sys

P = 19
M = 6
N = 5
D_ASC = (56, -1512, 12600, -46200, 83160, -72072, 24024)
ZERO = (0,)*M
ONE = (1,)+(0,)*(M-1)
RHO = (0,1)+(0,)*(M-2)


def require(test, reason):
    if not test:
        raise RuntimeError(reason)


def pin_inputs(repo):
    rows = Path(__file__).with_name("PINNED.tsv").read_text(encoding="utf-8").splitlines()
    require(len(rows) == 3 and rows[0] == "packet\tmanifest_sha256", "pin shape")
    seen = set()
    for row in rows[1:]:
        name, expected = row.split("\t")
        require(Path(name).name == name and name not in seen and len(expected) == 64,
                "pin name/hash shape")
        seen.add(name)
        folder = repo / "ai-generated" / "research" / name
        raw = (folder / "SHA256SUMS").read_bytes()
        require(sha256(raw).hexdigest() == expected, "manifest pin: " + name)
        leaves = set()
        for line in raw.decode("utf-8").splitlines():
            digest, leaf = line.split("  ", 1)
            require(Path(leaf).name == leaf and leaf not in leaves and len(digest) == 64,
                    "payload pin shape: " + name)
            leaves.add(leaf)
            require(sha256((folder / leaf).read_bytes()).hexdigest() == digest,
                    "payload mismatch: " + name + "/" + leaf)
        require("README.md" in leaves, "missing proof input: " + name)
    return len(seen)


def check_derivative():
    l7 = [(-1)**(7-k)*comb(7,k)*comb(7+k,k) for k in range(8)]
    require(tuple(k*l7[k] for k in range(1,8)) == D_ASC, "exact derivative coefficients")
    require(P == 19 and M == 6 and N == 5 and all(P % j for j in range(2,5)),
            "only the fixed prime and dimensions")
    require(D_ASC[-1] % P and all(j % P for j in range(1,6)), "coefficient units")
    return [c*pow(D_ASC[-1],-1,P) % P for c in D_ASC]


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def add(a,b,co=1):
    out = [0]*max(len(a),len(b))
    for i,x in enumerate(a):
        out[i] = x
    for i,x in enumerate(b):
        out[i] = (out[i]+co*x) % P
    return trim(out)


def mul(a,b):
    if not a or not b:
        return []
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] = (out[i+j]+x*y) % P
    return trim(out)


def divrem(a,b):
    require(bool(b), "zero Euclidean divisor")
    i0 = pow(b[-1],-1,P)
    r = a[:]
    q = [0]*max(0,len(a)-len(b)+1)
    while len(r) >= len(b):
        j = len(r)-len(b)
        q[j] = r[-1]*i0 % P
        for k,x in enumerate(b):
            r[k+j] = (r[k+j]-q[j]*x) % P
        trim(r)
    return trim(q),r


def gcdex(a,b):
    r,s = a,b
    u,v,w,z = [1],[],[],[1]
    while s:
        q,t = divrem(r,s)
        r,s = s,t
        u,w = w,add(u,mul(q,w),-1)
        v,z = z,add(v,mul(q,z),-1)
    require(bool(r), "zero base gcd")
    h = pow(r[-1],-1,P)
    g,u,v = ([h*x % P for x in ar] for ar in (r,u,v))
    require(add(mul(u,a),mul(v,b)) == g, "base bezout multiply-back")
    qa,ra = divrem(a,g)
    qb,rb = divrem(b,g)
    require(not ra and not rb and mul(qa,g) == a and mul(qb,g) == b,
            "base gcd divisions multiply-back")
    return g,u,v


class Ring:
    def __init__(self, d):
        self.d = d

    @staticmethod
    def kadd(a,b,co=1):
        return tuple((x+co*y) % P for x,y in zip(a,b))

    @staticmethod
    def kscale(a,c):
        return tuple(x*c % P for x in a)

    def kmul(self,a,b):
        if a == ZERO or b == ZERO:
            return ZERO
        z = [0]*(2*M-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                z[i+j] = (z[i+j]+x*y) % P
        for j in range(len(z)-1,M-1,-1):
            lead = z[j]
            for k,x in enumerate(self.d):
                z[j-M+k] = (z[j-M+k]-lead*x) % P
        require(not any(z[M:]), "base monic remainder bounds")
        return tuple(z[:M])

    @staticmethod
    def ptr(a):
        while a and a[-1] == ZERO:
            a.pop()
        return a

    def padd(self, a,b,co=1):
        out = [ZERO]*max(len(a),len(b))
        for i,x in enumerate(a):
            out[i] = x
        for i,x in enumerate(b):
            out[i] = self.kadd(out[i],x,co)
        return self.ptr(out)

    def pmul(self, a,b):
        if not a or not b:
            return []
        out = [ZERO]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j] = self.kadd(out[i+j],self.kmul(x,y))
        return self.ptr(out)

    def monic_rem(self,a,b):
        require(len(b) == N+1 and b[-1] == ONE, "degree-five monic role modulus")
        out = list(a)
        for j in range(len(out)-1,N-1,-1):
            lead = out[j]
            for i,x in enumerate(b):
                out[j-N+i] = self.kadd(out[j-N+i],self.kmul(lead,x),-1)
        require(all(row == ZERO for row in out[N:]), "ordered role monic reduction bounds")
        return out[:N]+[ZERO]*max(N-len(out),0)

    def imul(self,a,b):
        out = [[ZERO]*N for _ in range(N)]
        for j in range(N):
            for i in range(N):
                u = ZERO
                for k in range(N):
                    u = self.kadd(u,self.kmul(a[i][k],b[k][j]))
                out[i][j] = u
        return out

    def det_permutation(self,a):
        out,count = ZERO,0
        for perm in permutations(range(N)):
            term = ONE
            for i,j in enumerate(perm):
                term = self.kmul(term,a[i][j])
            parity = sum(perm[i]>perm[j] for i in range(N) for j in range(i+1,N))
            out = self.kadd(out,term,(-1)**parity)
            count += 1
        require(count == 120,"signed determinant operation cap")
        return out

    def det_newton(self,a):
        traces = [ZERO]
        b = a
        for k in range(1,N+1):
            v = ZERO
            for i in range(N):
                v = self.kadd(v,b[i][i])
            traces.append(v)
            if k < N:
                b = self.imul(b,a)
        elem = [ONE]
        for k in range(1,N+1):
            v = ZERO
            for j in range(1,k+1):
                v = self.kadd(v,self.kmul(elem[k-j],traces[j]),(-1)**(j-1))
            elem.append(self.kscale(v,pow(k,-1,P)))
        return elem[N]


def ordered_hull(r):
    h = [tuple(r.d[i+j+1] if i+j+1 <= M else 0 for i in range(M)) for j in range(N+1)]
    require(len(h) == 6 and h[-1] == ONE, "monic divided-difference degree")
    require(r.pmul([r.kscale(RHO,-1),ONE],h) == [r.kscale(ONE,k) for k in r.d],
            "exact first synthetic quotient within monic base")
    return h


def role_equation(r, h):
    s,q = [RHO,ONE],[ZERO,RHO]
    pp = [None]*4+[[ONE],[]]
    for j in range(3,-1,-1):
        term = r.pmul(s,pp[j+1])
        step = r.padd(term,r.pmul(q,pp[j+2]),-1)
        pp[j] = r.padd(step,[r.kscale(ONE,r.d[j+2])])
    pp = pp[:5]
    compare = [r.ptr(h[j+1:]) for j in range(5)]
    require(pp == compare, "double omission quotient independent construction")
    g, power = [],ONE
    for j, (coef, c) in enumerate(zip(pp,[16,9,6,9*pow(2,-1,P),18*pow(5,-1,P)])):
        require(len(coef) <= 5-j, "quartic quotient coefficient cap")
        role = r.kscale(power,c)
        g = r.padd(g,r.pmul(coef,[role]))
        power = r.kmul(power,RHO)
    require(len(g) <= N, "role form A-degree bound")
    return g


def compact(a):
    return json.dumps(a,sort_keys=True,separators=(",",":"))


def digest(a):
    return sha256((compact(a)+"\n").encode("ascii")).hexdigest()


def main():
    require(len(sys.argv) == 2, "usage: selector.py REPO_ROOT")
    count = pin_inputs(Path(sys.argv[1]).resolve(strict=True))
    r = Ring(check_derivative())
    h = ordered_hull(r)
    g = role_equation(r,h)
    cols = [r.monic_rem([ZERO]*i+g,h) for i in range(N)]
    mat = [list(row) for row in zip(*cols)]
    det = r.det_permutation(mat)
    require(det == r.det_newton(mat),"independent determinant equality over the base algebra")
    divisor, u, v = gcdex(r.d,trim(list(det)))
    print(compact({"prime":P,"input_pins":count,"base_degree":M,
                   "relative_degree":N,"ordered_roles_degree":M*N,
                   "role_polynomial_T_then_Rho":g,"base_hull_ascending":r.d,
                   "determinant_ascending_Rho":det,"matrix_columns_sha256":digest(cols),
                   "base_monic_gcd_ascending":divisor,"base_gcd_degree":len(divisor)-1,
                   "bezout_coefficients":[u,v],"multiply_back":True,
                   "independent_determinants_agree":True,"guard_erasure":False}))


if __name__ == "__main__":
    main()
