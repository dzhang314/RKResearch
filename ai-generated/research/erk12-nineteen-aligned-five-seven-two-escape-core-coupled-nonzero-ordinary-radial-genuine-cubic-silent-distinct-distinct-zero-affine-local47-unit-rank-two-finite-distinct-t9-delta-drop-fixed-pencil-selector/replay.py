"""One fixed T=9 residual: both genuine Delta-drop roots and their finite lines."""
from ast import literal_eval
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
import resource
import signal
import sys

P = 47
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector",
        "fdcd07bb4b0f41564537e6a0b77f3a3e16dfcc1654c119c666906bef39f7310f"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-drop-hasse-pencil-selector",
        "8cc195ecaf009b8ffb7fe6da52989d4bfd0151c65fb17ff553ad538e592f9bcf"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector",
        "8c2d0f9fa7fa17c3a7c81bf7bd853139abc8c9042145225394601998100dc5d8"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-finite-distinct-delta-drop-hasse-compensated-plane",
        "e670365f30683fe7d2319c5cb0d2a35b07bf4f477c0218e8974168cf217dbdd6"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-primitive-inverse-plane",
        "2e05a72bd24b8b23ed513736ebf231d784671775064f3d769279bf03e74e4f61"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nine-twenty-three-physical-disc",
        "0a34c4c76986c393cafd975d06ea600f3bc486b940276643061460bc7e0a2991"
    ]
]
RECEIPTS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector/receipt.txt",
        "fc3bb3a28ffc6471cb2832b946a1a1f84981a02cd445b9e623502448c843a182"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector/receipt.txt",
        "eb8ff93cd37c5cd380653418600be15c2b00c8a126e1d75b6a2aa519187b9774"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector/receipt.txt",
        "774015551f76e1e54518699285b640cf72e869437dc7e382bbd949c0340925c3"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-drop-hasse-pencil-selector/replay.py",
        "22791eff90a57fa59e66d446bb341b4e167ba2cb851048ef9c475caf83d3b010"
    ]
]
INJECTION = "    if g != one:\n        x = ((),(1,))\n        xg = br(x,g)\n        h = one\n        for _ in range(47):\n            h = br(bm(h,xg),g)\n        paid_rational = bg(g,ba(h,bs(x,-1)))\n        assert not br(g,paid_rational)\n        print(\"exact ground-field lambda guard before and after\",wpack(g),wpack(paid_rational),flush=True)\n        g = paid_rational\n"
incoming = 0

def dg(a):
    return len(a)-1

def pt(a):
    v = [x % P for x in a]
    while v and v[-1] == 0:
        v.pop()
    return tuple(v)

def c(a):
    return pt((a,))

def sc(a,k):
    return pt(x*k for x in a)

def add(a,b):
    n = max(len(a),len(b))
    return pt((a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0)
              for i in range(n))

def sub(a,b):
    return add(a,sc(b,-1))

def mul(a,b):
    if not a or not b:
        return ()
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                v[i+j] += x*y
    return pt(v)

def pd(a,b):
    assert b
    if len(a) < len(b):
        return (),a
    a = list(a)
    u = pow(b[-1],-1,P)
    out = [0]*(len(a)-len(b)+1)
    for i in reversed(range(len(out))):
        x = a[i+len(b)-1]*u % P
        out[i] = x
        if x:
            for j,y in enumerate(b):
                a[i+j] = (a[i+j]-x*y) % P
    assert not any(a[len(b)-1:])
    return pt(out),pt(a[:len(b)-1])

def exact(a,b):
    q,r = pd(a,b)
    assert not r and mul(q,b) == a
    return q

def monic(a):
    assert a
    return sc(a,pow(a[-1],-1,P))

def gcd(a,b):
    while b:
        a,b = b,pd(a,b)[1]
    return monic(a) if a else ()

def derivative(a):
    return pt(i*a[i] for i in range(1,len(a)))

def pc(a):
    return pt((a,))

def power(a,n):
    out = (1,)
    for _ in range(n):
        out = mul(out,a)
    return out

def wire(a):
    return bytes(a).hex() if a else "-"

def checked(path,digest):
    global incoming
    with path.open("rb") as src:
        raw = src.read(256*1024-incoming+1)
    incoming += len(raw)
    assert incoming <= 256*1024
    assert sha256(raw).hexdigest() == digest,path
    return raw

def cap(kind,limit):
    _,hard = resource.getrlimit(kind)
    if hard != resource.RLIM_INFINITY:
        limit = min(hard,limit)
    resource.setrlimit(kind,(limit,limit))

def timeout(_sig,_frame):
    raise SystemExit("OPEN requested cap")

def at(a,x):
    h = 0
    for c in reversed(a):
        h = (h*x+c)%P
    return h

def rtrim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def ra(a,b):
    return rtrim(add(a[i] if i<len(a) else (),b[i] if i<len(b) else ())
                 for i in range(max(len(a),len(b))))

def rm(a,b):
    v = [()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] = add(v[i+j],mul(x,y))
    return rtrim(v)

def build(src):
    lo = "    # Polynomials in the normalized low pencil parameter lambda, over K.\n"
    hi = '\nif __name__ == "__main__":\n'
    assert src.count(lo)==src.count(hi)==1
    body = lo+src.split(lo,1)[1].split(hi,1)[0]
    a = "    assert bg(g,bder(g)) == one\n"
    assert body.count(a)==1
    body = body.replace(a,a+INJECTION,1)
    body = body.replace("fixed q0 Delta-drop orbit","selected T=9 Delta-drop pair")
    body = body.replace("EMPTY q0 Delta-drop orbit: exact alpha", "EMPTY T=9 Delta-drop pair: exact alpha")
    body,n = re.subn(r'([ ]+print\("(EMPTY|OPEN)[^\n]+\n)        return\n',
                     lambda m:m[1]+'        return "'+m[2]+'"\n',body)
    assert n==6
    assert "oriented rho,y" in body
    wrapper = "def inverse(b0,mline,km,ki,kt):\n"+body.rstrip()+'\n    return "OPEN"\n'
    env = dict(globals())
    exec(compile(wrapper,"q0-shared-inverse-kernel-ground-guard-only","exec"),env)
    return env["inverse"]

def main():
    assert __debug__ and len(sys.argv) <= 2
    cap(resource.RLIMIT_AS,128*1024**2)
    cap(resource.RLIMIT_CPU,4)
    cap(resource.RLIMIT_FSIZE,16*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,5)
    root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    for d,h in PINS:
        folder = root/d
        for line in checked(folder/"SHA256SUMS",h).decode("ascii").splitlines():
            h,n = line.split("  ",1)
            assert Path(n).name == n
            checked(folder/n,h)
    big,tri,quo,ds,src = (checked(root/n,h).decode("ascii") for n,h in RECEIPTS)
    t = big.splitlines()
    assert len(t)==5 and t[-2].endswith(
        "Delta-drop scale support 2601 degree 1 other TRI/DELTA/H13 blocks not evaluated"
    )
    assert t[-1] == "OPEN restricted scale support; no physical lifts inferred"
    ts = tri.splitlines()
    assert ts[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in ts if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec) == 7
    assert sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest() == LEDGER
    tag,a = rec[1].split()
    tr = bytes.fromhex(a)
    assert tag == "TRIPLES" and len(tr) == 324 and all(x < P for x in tr)
    _,dn,dr,qw,jw = rec[2].split()
    q,j = tuple(bytes.fromhex(qw)),tuple(bytes.fromhex(jw))
    assert (int(dn),int(dr),len(q),len(j))==(1642,1,1643,1642)
    assert sha256(bytes(q)).hexdigest()=="3143266d4a6253dde9d384409dc9032e488e834cdf4ce8220432660df228ddc9"
    assert not at(q,9)
    old_r = (-at(j,9))%P
    zero_pivot_rows = [s.split() for s in ds.splitlines() if s.startswith("OPEN-factor ")]
    assert len(zero_pivot_rows)==5 and all(at(tuple(bytes.fromhex(w[3])),9) for w in zero_pivot_rows)

    raw = [[tuple(pt(tr[i*108+j*36+k*12:i*108+j*36+(k+1)*12])
                    for k in range(3)) for j in range(3)] for i in range(3)]
    rr = [
        [tuple(sc(x,w) for x in p) for p in row] for w,row in zip((1,2,10),raw,strict=True)]
    assert rr[0][0] == rr[1][0] == rr[2][0]
    dd = rr[0][0]
    qq = quo.splitlines()
    assert len(qq)==4 and qq[-1]=="all three high minors share Delta generically; no high-minor scale cut"
    W = {}
    for ln,(i,k) in zip(qq[:3],combinations(range(3),2),strict=True):
        prefix = f"FULL-POLYNOMIAL-DIVIDE {i} {k} exact quotient wires "
        assert ln.startswith(prefix)
        row = tuple(tuple(bytes.fromhex(h)) for h in literal_eval(ln.removeprefix(prefix)))
        assert len(row)==3 and all(pt(x)==x and dg(x)<=11 for x in row)
        u,v = rr[i][1:]
        a,b = rr[k][1:]
        assert rm(dd,row) == ra(rm(u,b),tuple(sc(x,-1) for x in rm(a,v)))
        W[i,k] = pt(at(x,9) for x in row)
        W[k,i] = sc(W[i,k],-1)
    for i in range(3):
        W[i,i] = ()
    a = [[pt(at(x,9) for x in p) for p in row] for row in rr]
    delta = a[0][0]
    assert delta == (43,35,41) == sc(mul(pt((-3,1)),pt((-42,1))),41)
    assert gcd(delta,derivative(delta))==(1,)
    assert old_r==23 and at(delta,23)==24
    print("fixed T=9 Delta",wire(delta),"roots",3,42,
          "admitted rank-zero witness",old_r,"old witness Delta",at(delta,old_r),flush=True)

    solver = build(src)
    outcomes = []
    def km(a,b):
        assert len(a)<=1 and len(b)<=1
        return mul(a,b)
    def ki(a):
        assert len(a)==1 and a[0]
        return pc(pow(a[0],-1,P))

    for r in (3,42):
        assert not at(delta,r)
        U,V = tuple(at(row[1],r) for row in a),tuple(at(row[2],r) for row in a)
        print("actual candidate r",r,"U,V",U,V,flush=True)
        ids = [i for i,u in enumerate(U) if u]
        if not ids:
            if any(V):
                print("EMPTY U=0,V!=0 by genuine high equations",flush=True)
                outcomes.append("EMPTY")
            else:
                print("OPEN unexpected universal base; no preferred pivot",flush=True)
                outcomes.append("OPEN")
            continue
        i = ids[0]
        ui = pow(U[i],-1,P)
        b0 = (-V[i]*ui)%P
        if any((b0*u+v)%P for u,v in zip(U,V,strict=True)):
            print("EMPTY incompatible three high rows",flush=True)
            outcomes.append("EMPTY")
            continue
        low = tuple((at(W[i,j],r)*ui%P,U[j]*ui%P) for j in range(3))
        assert low[i]==(0,1)
        checks = tuple((U[j]*low[k][0]-U[k]*low[j][0]-at(W[j,k],r))%P
                       for j,k in combinations(range(3),2))
        assert all((U[j]*low[k][1]-U[k]*low[j][1])%P==0 for j,k in combinations(range(3),2))
        if any(checks):
            print("EMPTY inconsistent exact low-plane equations",checks,flush=True)
            outcomes.append("EMPTY")
            continue
        print("actual available high row",i,"forced b",b0,"normalized affine low reads",low,flush=True)
        outcomes.append(solver(pc(b0),tuple(tuple(pc(v) for v in row) for row in low),km,ki,1))
    assert len(outcomes)==2 and all(s in ("EMPTY","OPEN") for s in outcomes)
    print("both physical Delta-root outcomes",tuple(outcomes),flush=True)
    if outcomes == ["EMPTY","EMPTY"]:
        print("EMPTY only remaining TRI1642 Delta-drop scale T=9, guarded branch",flush=True)
    else:
        print("OPEN T=9 Delta-drop tuples; no physical lifts",flush=True)

if __name__ == "__main__":
    main()
