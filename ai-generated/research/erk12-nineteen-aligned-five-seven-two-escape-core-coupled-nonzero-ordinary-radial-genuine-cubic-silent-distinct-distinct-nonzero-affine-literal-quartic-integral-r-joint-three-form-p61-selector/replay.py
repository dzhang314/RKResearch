#!/usr/bin/env python3
"""Held factors-only p61 joint three-form test; no new R-polynomial norms."""
from hashlib import sha256
from pathlib import Path
import resource

resource.setrlimit(resource.RLIMIT_CPU, (4, 5))
resource.setrlimit(resource.RLIMIT_AS, (256 << 20, 256 << 20))
from flint import __version__, fmpz_mod_poly_ctx

assert __version__ == "0.9.0"
p = 61
C = fmpz_mod_poly_ctx(p)
PARENT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-integral-r-homogeneous-support-p61"
SRC = "61a38b05b6c96f078ea3e7ff3ec2d5d8eed734d8e0fc07d8beb2d6c321321ad5"
REC = "4c40eb43a6767cd572d90e1910a75a297881a269f85ca0c0808ea02f03030d10"

EXPECTED = [
    (1,2,"1501","old-square,all-square-0,all-square-1"),
    (1,2,"1e01","E,old-square,all-square-1"),
    (1,1,"2601","-"),
    (1,1,"3c01","-"),
    (2,4,"080101","old-square,all-square-0,all-square-1"),
    (2,2,"083b01","old-square,all-square-0,all-square-1"),
    (2,2,"332e01","E,old-square,all-square-1"),
    (7,1,"16240a251b0f1a01","-"),
    (10,1,"16060f301b323a0a2d3801","-"),
    (17,1,"0e1f063b240c13053b10382233142c242101","-"),
]

def read(name, digest):
    path = Path(__file__).resolve().parent.parent/PARENT/name
    with path.open("rb") as f:
        a = f.read(16385)
    assert len(a) <= 16384 and sha256(a).hexdigest() == digest
    return a.decode("utf-8")

def iv(n):
    return pow(n, -1, p)

def fragment():
    s = read("replay.py", SRC)
    a,b = "class XPoly:\n","\ndef norm(b,s):\n"
    assert s.count(a) == s.count(b) == 1
    mid = s[s.index(a):s.index(b)]
    assert "def frame(R, reciprocal):" in mid and "def main(" not in mid
    return compile(mid,"pinned-read-only-frame.py","exec")

def receipt():
    rows = []
    rec = read("receipt.txt", REC)
    assert "reciprocal-chart joint 56 " in rec
    for line in rec.splitlines():
        if line.startswith("OPEN factor "):
            a,b,d,n,w,tag,drop = line.split()
            assert (a,b,tag) == ("OPEN","factor","drops")
            rows.append((int(d),int(n),w,drop))
    assert rows == EXPECTED and sum(d*n for d,n,_,_ in rows) == 56
    assert sum(d for d,_,_,_ in rows) == 44
    return rows

def field(q):
    n = q.degree()
    assert 1 <= n <= 17 and q.is_monic() and q.is_irreducible()

    class K:
        __slots__ = ("a",)

        def __init__(self,a):
            self.a = (C([a % p]) if isinstance(a,int) else a) % q

        def __add__(self,b):
            return K(self.a+cc(b).a)

        __radd__ = __add__

        def __neg__(self):
            return K(-self.a)

        def __sub__(self,b):
            return K(self.a-cc(b).a)

        def __rsub__(self,b):
            return K(cc(b).a-self.a)

        def __mul__(self,b):
            return K(self.a*cc(b).a)

        __rmul__ = __mul__

        def __pow__(self,k):
            assert 0 <= k <= 8
            a = K(1)
            for i in range(k):
                a = a*self
            return a

        def __eq__(self,b):
            return self.a == cc(b).a

    def cc(a):
        return a if isinstance(a,K) else K(a)

    def coef(a,i):
        return int(a.a[i]) if a.a.degree() >= i else 0

    def cap(a,_):
        assert a.a.degree() < n
        return a

    return {"Z":K(0),"ONE":K(1),"cc":cc,"coef":coef,"cap":cap,
            "iv":iv,"p":p},K(C([0,1]))

def wire(a):
    return bytes(map(int,a.a.coeffs())).hex() if a.a.degree() >= 0 else "-"

def main():
    code = fragment()
    weight = {"EMPTY":0,"OPEN":0}
    for d,n,u,ledger in receipt():
        fac = C(list(bytes.fromhex(u)))
        assert fac.degree() == d
        env,r = field(fac)
        exec(code,env)
        zero = env["Z"]
        B,S,G,basics = env["frame"](r,True)
        dd,E,od,c = G
        assert c != zero and all(a != zero for a in basics)
        drops = [name for name,a in (("d",dd),("E",E),("old-square",od),("B2",B[2]))
                 if a == zero]
        if all(B[i] == zero for i in range(3)):
            drops.append("all-B")
        for i,s in enumerate(S):
            if all(s[j] == zero for j in range(6)):
                drops.append("all-square-"+str(i))
        assert (",".join(drops) or "-") == ledger
        # This authenticated support has B2 nonzero in every residue field.
        assert B.degree() == 2 and B[2] != zero
        re = [env["pseudo"](s,B,5,2,180,180)[1] for s in S]
        dt = env["det"](re[0],re[1])
        nz = [v for v in re if v.degree() >= 0]
        if dt != zero:
            rank,detail,finite = 2,wire(dt),0
        elif not nz:
            rank,detail,finite = 0,"both-zero",2
        else:
            rank = 1
            v,w = nz[0][0],nz[0][1]
            if w == zero:
                detail,finite = "unit-constant:"+wire(v),0
            else:
                assert all(a[0]*w-a[1]*v == zero for a in re)
                qval = B[2]*v*v-B[1]*v*w+B[0]*w*w
                detail = "[%s:%s]/%s" % (wire(-v),wire(w),wire(qval))
                finite = int(qval == zero)
        singular = E == zero or od == zero
        status = "OPEN" if finite or singular else "EMPTY"
        weight[status] += d
        print("factor",u,"degree",d,"multiplicity",n,"affine-rank",rank,"detail",detail,
              "finite-gcd-degree",finite,"infinity 0","drops",ledger,status)
    assert sum(weight.values()) == 44
    print("geometric scales EMPTY",weight["EMPTY"],"OPEN",weight["OPEN"])
    print("not tested: initial four, separate R28, and all true lifts")

if __name__ == "__main__":
    main()
