"""Original reflected unary comparisons and the dark old cardinal marker."""
from hashlib import sha256
from itertools import combinations
from math import comb
from os import environ
from pathlib import Path
import sys

R = Path(environ.get("RK_RESEARCH_DIR", Path(__file__).resolve().parent.parent))
P = R / "erk12-f15-three-live-common-z"
pin = (P / "MANIFEST.sha256").read_bytes()
assert sha256(pin).hexdigest() == "9d3ed661bfd5bc30919aa785b324cfe0f045e49b362d2da6ac4fcb28a80b9456"
for line in pin.decode().splitlines():
    h, name = line.split()
    assert sha256((P / name).read_bytes()).hexdigest() == h
sys.path.insert(0, str(P))
from arm import add, card, dot, I, mul, nodal, prim, scale, val
from rooted import density, graft, key, multi, phi_stage, phi_vec, size
from tableau import build, nz, O, OLDIDX, Z, zr


def equal(x, y):
    assert len(x) == len(y)
    for a, b in zip(x, y, strict=True):
        zr(a-b)


def linear(P, Q, n):
    return [sum(d*f[j] for d, f in zip(P, Q, strict=True)) for j in range(n)]


def run(name, en, calc):
    A, b, p = build()
    D, hooks, old, _, arm, corrections, raw, lam, _, _, _, _ = p
    K = nodal(old)
    a, c, w, one = raw
    zr(one-O)
    S = O-w
    clocks = [sum(row, Z) for row in A]
    equal([clocks[i] for i in OLDIDX], old)
    equal(clocks[15:], raw)
    T = [O-x for x in raw]
    Tall = [O-x for x in clocks]
    N = [row[15:]+[Z]*(4-i) for i, row in enumerate(A[15:])]
    ds = [[sum(b[15+k]*T[k]**j*N[k][i] for k in range(4))
           -b[15+i]*T[i]**(j+1)/(j+1) for i in range(4)] for j in range(3)]
    eta, rho = [row[:3] for row in ds[1:]]
    for d in ds:
        zr(d[3])
    equal(ds[0], [Z]*4)
    for d in eta+rho:
        nz(d)
    k = [val(K, x) for x in raw[:3]]
    v = arm["v"]
    nv = [dot(row[:3], v) for row in N[:3]]
    V = lambda p: [I(mul(card(raw, i), p), O, O)/lam[i] for i in range(4)]
    derivative = val(nodal(old[:-1]), w)
    nz(N[1][0])
    nz(derivative)
    zr(dot(eta, k))
    nz(dot(rho, k))
    zr(dot(eta, nv))
    nz(dot(rho, nv))

    # The original row, not an assigned high scalar amplitude:
    # Pstar vanishes at h,e,z, so only its physical w response survives.
    Pstar = nodal(old[:-1])
    G = add(prim(Pstar, O), scale(K, -O/9))
    zr(G.pop())
    equal([val(Pstar, x) for x in old[-4:]], [Z, Z, Z, derivative])
    equal(G, scale(corrections[5], derivative))

    T2P = mul(mul([O, -O], [O, -O]), Pstar)
    IG = I(mul([O, -O], G), O, O)
    IK = I(mul([O, -O], K), O, O)
    vg = V(G)
    rT = [ll*t for ll,t in zip(lam,T,strict=True)]
    zr(dot(rT, vg)-IG)
    zr(dot(rT[:3], k)-IK)
    zr(dot(rT[:3], nv)-dot([ll*t*t for ll,t in zip(lam[:3],T[:3],strict=True)],v)/2)
    zr(IG+IK/9-I(T2P,O,O)/2)
    zr(dot(b,[val(T2P,x) for x in clocks])-I(T2P,O,O))
    pool = b[14]+b[17]
    marker = nz(pool*derivative-lam[2]*v[2])
    discrepancy = [vg[i]-nv[i]+k[i]/9 for i in range(3)]
    zr(dot(rT[:3],discrepancy)-S*S*marker/2)
    vc = V(card(old,8))
    for i in range(2):
        zr(vc[i]-v[i]/derivative)
    zr(vc[2]-pool/lam[2])
    ev = nz(dot(eta,vc[:3]))
    bv = nz(dot(rho,vc[:3]))
    zr(ev-eta[2]*marker/(lam[2]*derivative))
    zr(bv-2*S*ev/3)

    # A second independent expression for the reflected boundary,
    # obtained from the actual eleven-exact integrated scalar cardinals.
    B = O-c
    beta = arm["beta"]
    m0 = IK
    m1 = I([Z]+mul([O,-O],K),O,O)
    M = I(mul(Pstar,nodal([a,c,O])),O,O)
    P0 = B*B*(B/3-S/2)
    D = S/3-beta*(S-B)
    zr(D*(pool*derivative-lam[2]*v[2])*S*(a-w)*(c-w)
       + M*D-2*P0*(m1-a*m0)/(B*S))

    pcalc = calc(A)
    def error(t):
        return dot(b,pcalc(t))-O/density(t)
    def marks(t,j):
        return sum((-1)**l*comb(j,l)*error(t+((),)*l) for l in range(j+1))

    Dfull=p[0]
    def poly(f):
        return [dot(row,f[:15]) for row in Dfull]
    def discrepancy_at(f,pp):
        return [f[15+i]-val(pp,x) for i,x in enumerate(raw)]

    bank=en(10)
    seen=[0,0,0,0]
    safe_q=[]
    mixed=False
    for n in range(1,11):
        for t in bank[n]:
            f=pcalc(t)
            u=pcalc((t,))
            pp=poly(f)
            dp=discrepancy_at(f,pp)
            L=linear([dot(q,f[:15]) for q in hooks],corrections,9)
            W=V(L)
            for j,i in enumerate(OLDIDX):
                zr(u[i]-I(pp,old[j],O)+val(L,old[j]))
            du=discrepancy_at(u,poly(u))
            equal(du[:3],[W[i]+dot(N[i],dp)+pp[8]*k[i]/9 for i in range(3)])
            seen[0]+=1
            zr(marks((t,),1)-marks(t,2)/2-dot(eta,dp[:3]))
            seen[1]+=1
            if n<=9:
                zr(marks((t,),2)-marks(t,3)/3-dot(rho,dp[:3]))
                seen[2]+=1
            if n==7 and all(size(x)<=5 for x in t):
                H=linear([dot(q,f[:15]) for q in hooks[2:]],
                         [card(old,j) for j in range(5,9)],9)
                equal(H[7:],[Z,Z])
                safe_q.append((H[5]-arm["K5"][4]*H[6],H[6]))
                equal(dp[:3],[Z]*3)
                zr(dot(eta,du[:3]))
                zr(dot(rho,du[:3]))
                seen[3]+=1
            if n==7 and 0 not in pp[8]:
                mixed=True
                equal(dp[:3],[-pp[8]*u for u in v])
                zr(pp[7]-(K[8]+w)*pp[8])
    assert mixed
    assert seen==[1205,1205,486,28]
    assert any(0 not in a*d-b*c for (a,b),(c,d) in combinations(safe_q,2))
    for n,rows in ((8,(eta,rho)),(9,(eta,))):
        t=((),)*(n-1)
        f=pcalc((t,))
        diff=discrepancy_at(f,poly(f))
        for d in rows:
            zr(dot(d,diff[:3]))
    print(name, "original unaries / first / second / safe checks", *seen)
    print("true safe rank two and mixed size7; reflected w marker",marker.str(19))
    print("literal per-w eta/rho read and T-moment mismatch",
          ev.str(19),bv.str(19),dot(rT[:3],discrepancy).str(19))


if __name__=="__main__":
    run("graft",graft,phi_stage)
    run("multisets",multi,phi_vec)
