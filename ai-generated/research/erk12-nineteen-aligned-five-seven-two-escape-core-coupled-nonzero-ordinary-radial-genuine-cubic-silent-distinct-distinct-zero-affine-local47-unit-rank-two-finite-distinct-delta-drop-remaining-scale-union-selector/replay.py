"""Held complement Delta-drop support: exact union plus one shared quotient kernel."""
from ast import literal_eval
from hashlib import sha256
from itertools import permutations
import os
from pathlib import Path
import re
import resource
import signal
import sys
from textwrap import dedent

P = 47
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector",
        "fdcd07bb4b0f41564537e6a0b77f3a3e16dfcc1654c119c666906bef39f7310f"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-five-quotient-selector",
        "c4763e7d7e291acacc714f04ecb83df5bab9e9c9766a045bec16b35a86a890ae"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t9-delta-drop-fixed-pencil-selector",
        "c04d2859664533cba54591e551834278d7507c31c1ac2204306015d757107ae0"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t5-delta-drop-cancelled-line-selector",
        "696bf118797f0d113f59d69eeecb9f41951ea58fa3a7f3eed5929642d7bb2125"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-drop-hasse-pencil-selector",
        "8cc195ecaf009b8ffb7fe6da52989d4bfd0151c65fb17ff553ad538e592f9bcf"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q2-vertical-double-r-base-selector",
        "e94317fe00da21b255d91f2da96f552807f362a67099db92e9674fee2a825f65"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts",
        "972d55e1d11b11959c32a2b692dabacb139350f4b341b8f4400d12c4945a0049"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector",
        "8c2d0f9fa7fa17c3a7c81bf7bd853139abc8c9042145225394601998100dc5d8"
    ]
]
FILES = {
    "big": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector/receipt.txt",
        "fc3bb3a28ffc6471cb2832b946a1a1f84981a02cd445b9e623502448c843a182"
    ],
    "small": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-five-quotient-selector/receipt.txt",
        "00b0812c4f554ece91494b61b6fa31292f36d9d6ed5d85723f4d29e2e334123c"
    ],
    "t9": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t9-delta-drop-fixed-pencil-selector/receipt.txt",
        "b3860b91a914524270a5a00ec15a45fe56a13ad016afc3332a91ebc83e3fa512"
    ],
    "t5": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t5-delta-drop-cancelled-line-selector/receipt.txt",
        "4dcb3e1dcecd5736dff8a52c9878ab495db66566afaa708ec9bf49a19aab6feb"
    ],
    "q0": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-drop-hasse-pencil-selector/receipt.txt",
        "9878608257ba6ee7b5b95a131f451a0b374cc70b2cdd4d46e172a7a97eef7dc6"
    ],
    "q2": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q2-vertical-double-r-base-selector/receipt.txt",
        "5667541594685a4e61281a02355817b007696eaf6a64e19a218dffdb826281c4"
    ],
    "tri": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    "dz": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector/receipt.txt",
        "774015551f76e1e54518699285b640cf72e869437dc7e382bbd949c0340925c3"
    ],
    "site": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/receipt.txt",
        "21e2aa96e4cf47f74bb6f8f0d6d1d4b9aa3296ab51f4a08925e2f8dc24825998"
    ],
    "quo": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector/receipt.txt",
        "eb8ff93cd37c5cd380653418600be15c2b00c8a126e1d75b6a2aa519187b9774"
    ],
    "kernel": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector/replay.py",
        "ed66b014fa115254a0936be7312778dbdad2841d4280e0e944b0ea4aba98bd1a"
    ]
}
incoming = 0
_KEEP = []

def cap(kind,limit):
    _,hard = resource.getrlimit(kind)
    if hard != resource.RLIM_INFINITY:
        limit = min(hard,limit)
    resource.setrlimit(kind,(limit,limit))

def timeout(_sig,_frame):
    raise SystemExit("OPEN arithmetic time cap")

def checked(path,digest):
    global incoming
    with path.open("rb") as src:
        out = src.read(512*1024-incoming+1)
    incoming += len(out)
    assert incoming <= 512*1024, "input cap"
    assert sha256(out).hexdigest() == digest,path
    return out

def section(src,lo,hi):
    assert src.count(lo)==src.count(hi)==1
    rest = src.split(lo,1)[1]
    assert hi in rest
    return lo+rest.split(hi,1)[0]

def shared(src,tr,quo_receipt):
    setup = section(src,"    from flint import fmpz_mod_poly_ctx\n","    q0 = C([10,16,28,7,1])\n")
    remain = "    return C,z,o,T,Delta,U,V,W,wire,exact\n"
    env = dict(globals())
    exec(compile("def setup(tr,quo_receipt):\n"+setup+remain,"shared-coefficient-kernel","exec"),env)
    keys = ("C","z","o","T","Delta","U","V","W","wire","exact")
    result = env["setup"](tr,quo_receipt)
    env.update(zip(keys,result,strict=True))
    ev = section(src,"    def evaluator(modulus,mode):\n","\n    d0,d1,d2 = Delta\n")
    exec(compile(dedent(ev),"shared-divided-pencil-kernel","exec"),env)
    return result,env["evaluator"]

def main():
    assert __debug__ and len(sys.argv) <= 2
    cap(resource.RLIMIT_AS,1024**3)
    cap(resource.RLIMIT_FSIZE,16*1024)
    cap(resource.RLIMIT_CPU,8)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,10)
    root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    for d,h in PINS:
        folder = root/d
        for line in checked(folder/"SHA256SUMS",h).decode("ascii").splitlines():
            h,n = line.split("  ",1)
            assert Path(n).name == n
            checked(folder/n,h)
    F = {k:checked(root/n,h).decode("ascii").splitlines() for k,(n,h) in FILES.items() if k!="kernel"}
    kn,kh = FILES["kernel"]
    source = checked(root/kn,kh).decode("ascii")
    assert "restricted known scales 2a01 remaining degree 1641" in F["big"][0]
    assert F["big"][-2].endswith("Delta-drop scale support 2601 degree 1 other TRI/DELTA/H13 blocks not evaluated")
    assert "restricted known scales 01 remaining 12150c121401" in F["small"][0]
    assert F["small"][-1] == "EMPTY restricted degree-five block by genuine divided projection"
    assert F["t9"][-1] == "EMPTY only remaining TRI1642 Delta-drop scale T=9, guarded branch"
    assert F["t5"][-1] == "EMPTY all four paid T=5 Delta-drop tuples by exact canonical lower read compensation"
    assert F["q0"][-1] == "EMPTY fixed q0 Delta-drop orbit by exact unit inverse-pencil equations"
    assert "common-double-scale 1e202a2e01 d2-unit 1e202a2e01 d2-drop 01 unpaid-scale 01" in F["q2"]
    assert F["q2"][-1] == "all four vertical scales force original z column to vanish at nonbase r"
    tri = F["tri"]
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec)==7
    assert sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest()==LEDGER
    tag,a = rec[1].split()
    tr = bytes.fromhex(a)
    assert tag=="TRIPLES" and len(tr)==324 and all(x<P for x in tr)

    (C,z,o,T,Delta,U,V,W,wire,exact),evaluator = shared(source,tr,F["quo"])

    def decode(s,n):
        a = bytes.fromhex(s)
        assert len(a)==n and all(x<P for x in a)
        return a

    blocks = []
    for i,(ln,(dn,dr)) in enumerate(zip(rec[2:],((1642,1),(5,2),(12,3),(4,4),(1,5)),strict=True)):
        tag,nn,mm,q,j = ln.split()
        assert tag=="TRI" and (int(nn),int(mm))==(dn,dr)
        q = decode(q,dn+1)
        decode(j,dn*dr)
        if i==0:
            assert sha256(q).hexdigest()=="3143266d4a6253dde9d384409dc9032e488e834cdf4ce8220432660df228ddc9"
        if i==1:
            assert q.hex()=="12150c121401"
        blocks.append((f"TRI{dr}",C(list(q)),dn))
    opens = [s.split() for s in F["dz"] if s.startswith("OPEN-factor ")]
    assert len(opens)==5
    for i,(_,n,d,q,j) in enumerate(opens):
        n,d = int(n),int(d)
        assert (n,d) == ((1,1),(1,1),(1,1),(2,1),(4,1))[i]
        q,j = decode(q,n+1),decode(j,2*n)
        assert j[n:]==bytes([1]+[0]*(n-1))
        blocks.append((f"DELTA{i+1}",C(list(q)),n))
    pat = r"one pinned scale/r pair (\([^()]+\)) (\([^()]+\)) canonical F=0,"
    m = re.match(pat,F["site"][0])
    assert m and "canonical M row-major exact residue coordinates "+str(((),)*12) in F["site"]
    a,b = (literal_eval(s) for s in m.groups())
    assert len(a)==14 and len(b)==13 and all(type(x) is int and 0<=x<P for x in a+b)
    blocks.append(("H13",C(list(a)),13))
    assert len(blocks)==11 and sum(n for _,_,n in blocks)==1686

    q0 = C([10,16,28,7,1])
    q2 = C([30,32,42,46,1])
    assert q2==(T+9)*(T+14)*C([45,23,1]) and blocks[3][1]==q2
    known = (blocks[0][1],blocks[1][1],q0,q2,T-5)
    union = o
    ledger = []
    for label,q,degree in blocks:
        assert q.degree()==degree and q.is_monic() and q.gcd(q.derivative()).is_one()
        remainder=q
        cuts=[]
        for factor in known:
            g=remainder.gcd(factor)
            cuts.append(g.degree())
            remainder=exact(remainder,g)
        extra=exact(remainder,union.gcd(remainder))
        union=union*extra
        ledger.append((label,degree,tuple(cuts),remainder.degree(),extra.degree(),wire(remainder)))
    assert union.is_monic() and union.gcd(union.derivative()).is_one() and union.degree()<=27
    assert all(union.gcd(q).is_one() for q in known)
    for row in ledger:
        print("fixed coverage block",*row,flush=True)
    print("remaining scale union degree",union.degree(),"wire",wire(union),flush=True)

    d0,d1,d2 = Delta
    drop2 = union.gcd(d2)
    good = exact(union,drop2)
    drop1 = drop2.gcd(d1)
    linear = exact(drop2,drop1)
    zero = drop1.gcd(d0)
    empty = exact(drop1,zero)
    assert good*linear*zero*empty==union
    assert good.gcd(d2).is_one() and linear.gcd(d1).is_one() and empty.gcd(d0).is_one()
    print("Delta strata quadratic,linear,nonzero constant,identically zero",
          tuple((p.degree(),wire(p)) for p in (good,linear,empty,zero)),flush=True)
    support = zero
    for mode,q in (("quadratic",good),("linear",linear)):
        if q.is_one():
            continue
        assert 1 <= q.degree() <= 27
        _,n,ct = evaluator(q,mode)
        g = q.gcd(n)
        assert g.is_monic() and (union%g).is_zero() and g.gcd(support).is_one()
        support = support*g
        print("remaining-block quotient",mode,wire(q),"necessary support",wire(g),"counts",ct,flush=True)
    assert (union%support).is_zero() and support.gcd(support.derivative()).is_one()
    print("remaining admitted Delta-drop necessary scale support",wire(support),
          "degree",support.degree(),flush=True)
    if support.is_one():
        print("EMPTY stated remaining scale set in the paid Delta-drop chart",flush=True)
    else:
        print("OPEN necessary scale factors only; recover actual r/clock separately",flush=True)

if __name__ == "__main__":
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
