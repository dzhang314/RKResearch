#!/usr/bin/env python3
"""Bounded exact C1 order-38 witness, never an incidence claim or a Lean run."""
from hashlib import sha256
from math import comb, factorial
from pathlib import Path
from types import ModuleType
import json
import sys

PILOT = "ai-generated/research/sdirk8-center-one-b2-initial-q-exact-pilot"
HELPER = "6acdbbbe51d151f910c9f2eb0140847c2c1939a7edbcbd45cf026ce07d7875eb"
PREVIOUS = "b1505eeff6856de08be1d73e7f7162cd0b8f02dab213ff644b7a4b4d4db7723d"
BASELINE = "944ae890a5f88c612506728fb5d7061700f38ff4"
SOURCE = "ai-generated/lean/RKCert/ReviewedNative"
EXTRA = {
    "SDIRK8CleanOpeningArchiveHistoricalMomentTables.lean": "0303b6972eb3a036c9a71a0de67df941563b67d51c45d98b44fb7a55bc17bcf8",
    "SDIRK8CleanOpeningArchiveHistoricalClockSlots.lean": "0a04542863e968990634f9b6ef84c55f36397f4e701c27c46376ac89860f0be6",
    "SDIRK8CleanOpeningArchiveHistoricalWordDual.lean": "4806709fdad8cc097ed158aa8ea45a1bcd45226dd9d5002bb726e16d7e8f3d56",
    "SDIRK8CleanOpeningArchiveHistoricalOrdinaryRows.lean": "6da3899ced28714d85fb803856f7b87b6e73773243bbdd5a5acd97bfa9a66b3d",
    "SDIRK8CleanOpeningArchiveHistoricalMinorPolynomial.lean": "3bee673043faa391b552b56c38f7f8b7d2136e0fa10037d57b6b7b606148e073",
    "SDIRK8CleanOpeningArchiveBrackets.lean": "64fd8ecd4e1eb097485631d81c23cb993d2c33ec66f8a1e427c7091f00f803b5",
    "SDIRK8CleanOpeningArchiveForward.lean": "bf8a4f7ac10a7294a2e6f3ebb7b5d22ce7d4b2ac4cf3dacc33ca283f87064743",
    "SDIRK8CleanOpeningArchiveHead.lean": "64add2b595def1b24cb66c1f7bb0ed2aa08aa4278e0034eee668c25061aed4a3",
    "SDIRK8CleanOpeningArchiveParameters.lean": "fc67ec8323b86b464ac4b5f04df227ec89dc6f3fe7252415e092b406545adf1a",
    "SDIRK8CleanOpeningArchiveVerticalCenter1I38Candidate.lean": "f8ffdb87b6d8824cbbf52426388de585cc51d5844dd3393ce697c296131e8fdd",
    "SDIRK8CleanOpeningArchiveVerticalCenter1RawQOrderTwo.lean": "1176860d89b367d3c65b2f7392830676a13028aef8f96d5702aa631e5068adf5",
    "SDIRK8CleanOpeningArchiveVerticalCenter1RawInternalCutoff.lean": "d3e0bb470b35f816d846e3928b23add86830096e762d9d2628a8f465b20a70b7",
    "SDIRK8CleanOpeningArchiveVerticalCenter2Suffix.lean": "b4361ed6d6f3578065197e98d44c8b06a102112b33a10e695c79d4457922d3f9",
    "SDIRK8CleanOpeningFourRows.lean": "dd78e1f883fa3ec8ebf3005ea25d365a2084f6598b83a4deae62dae555541267",
}
MAX_EXP, MAX_BITS, MAX_MUL = 6600, 131072, 90000
P, URES = 1031, 559
N, M = 8, 6
MA = tuple(40320 // factorial(j) for j in range(9))
W = N + 1
B = None


def req(ok, msg):
    if not ok:
        raise ValueError(msg)


def checked(path, pin, cap):
    req(path.is_file() and path.stat().st_size <= cap, f"{path.name}: size")
    data = path.read_bytes()
    req(sha256(data).hexdigest() == pin, f"{path.name}: pin")
    return data


def load_inputs(repo):
    path = repo / PILOT / "exact-b2-initial-q.py"
    raw = checked(path, HELPER, 65536)
    prev = json.loads(checked(repo / PILOT / "receipt.json", PREVIOUS, 65536))
    req(prev["qraw_nonzero"] == [False] * 4, "prior initial q flags")
    for f, h in EXTRA.items():
        checked(repo / SOURCE / f, h, 65536)
    helper = ModuleType("pinned_c1_b2")
    helper.__file__ = str(path)
    sys.modules[helper.__name__] = helper
    exec(compile(raw, str(path), "exec"), helper.__dict__)
    req(len(helper.PINS) == 45 and helper.D == 1470 and helper.K == 2**46 * 7**4, "inherited schema")
    rows, slots, prior = helper.input_rows(repo)
    helper.CUBIC = ((1470**2*268,-1470**2*111),(-1470*1785,1470*735),(2880,-1080))
    helper.MAX_D_POWER, helper.MAX_BITS, helper.MAX_MUL = MAX_EXP, MAX_BITS, MAX_MUL
    powers = [1]
    for _ in range(MAX_EXP):
        powers.append(powers[-1] * 1470)
    helper.POW = tuple(powers)
    return helper, rows, slots, prior, prev


def ez():
    return B.E(B.ZERO)


def decode(obj):
    x = tuple(int(a) for a in obj["numerator"])
    req(len(x) == 6 and all(abs(a).bit_length() <= 4096 for a in x), "prior scalar size")
    return B.E(x, int(obj["exponent"]))


class T:
    __slots__ = ("a",)
    def __init__(self, a):
        self.a = tuple(a)
        req(len(self.a) in (N + 1, M + 1), "series width")

    def __add__(self, y):
        return T(x + z for x, z in zip(self.a, y.a, strict=True))

    def __neg__(self):
        return T(-x for x in self.a)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        req(len(self.a) == len(y.a), "convolution width")
        n = len(self.a)
        z = [ez() for _ in range(n)]
        for i, a in enumerate(self.a):
            if a.c == B.ZERO:
                continue
            for j, b in enumerate(y.a[:n-i]):
                if b.c != B.ZERO:
                    z[i+j] = z[i+j] + a*b
        return T(z)

    def times_int(self, n):
        return T(B.E(B.vscale(c.c, n), c.e) for c in self.a)

    def __pow__(self, n):
        req(0 <= n <= max(N, 6) and type(n) is int, "small series power")
        if n == 0:
            return tl(1)
        a = self
        for _ in range(n - 1):
            a = self*a
        return a


def tl(k):
    return T((B.el(k),) + (ez(),) * (W - 1))


def const(e):
    return T((e,) + (ez(),) * (W - 1))


def same_e(x, y):
    return B.equal(x, y, MAX_EXP)


def same_t(x, y):
    return all(same_e(a,b) for a,b in zip(x.a,y.a,strict=True))


def zero_window(x):
    return all(a.c == B.ZERO for a in x.a)


def exact_gate_coeffs(rows):
    """First construction: total-degree <=8 Hasse reads of the pinned tensor."""
    keys = tuple((i,j) for i in range(N+1) for j in range(N+1-i))
    req(len(keys) == 45, "Hasse slots")
    xp = [B.ONE]
    for _ in range(42):
        xp.append(B.vmul(xp[-1], B.X))
    u = B.qpowers((0,1))
    v = B.qpowers((1,1))
    S = {k: ez() for k in keys}
    for k, row in enumerate(rows):
        for j, cs in enumerate(row):
            H = []
            for r in range(N+1):
                a = B.ZERO
                for i in range(r,len(cs)):
                    if cs[i]:
                        a = B.vadd(a, B.vscale(xp[i-r],cs[i]*comb(i,r)*B.POW[42-i]))
                H.append(B.E(a,42-r))
            A = []
            for r in range(N+1):
                z = [0,0]
                for b in range(r+1):
                    if b <= j and r-b <= k:
                        a = B.qmul(u[k], v[j-b])
                        w = comb(j,b)*comb(k,r-b)
                        z[0] += w*a[0]
                        z[1] += w*a[1]
                A.append(B.E(B.vals(z+[0,0,0,0])))
            for i, r in keys:
                S[i,r] = S[i,r] + H[i]*A[r]
    a = B.E(B.X,1)
    factors = [B.el(B.K*comb(6,i)) * a**(6-i) for i in range(7)]
    C = {}
    for i, j in keys:
        e = ez()
        for l in range(min(6,i)+1):
            e = e + factors[l]*S[i-l,j]
        req(e.e <= 48-i, "raw Hasse exponent cap")
        C[i,j] = e
    return S,C


def weights_and_candidate(rows, prior, prev):
    S,C = exact_gate_coeffs(rows)
    req(S[0,0].c == B.ZERO and C[0,0].c == B.ZERO, "exact cubic gate")
    req(S[0,1].at(42) == prior, "exact prior A01")
    for n,k in zip(("C10","C01","C20","C11","C02"),((1,0),(0,1),(2,0),(1,1),(0,2)),strict=True):
        req(same_e(C[k],decode(prev["mixed_raw"][n])), f"prior {n}")
    d = C[1,0]
    a = B.E(B.X,1)
    req(same_e(C[0,1],-d*a**2), "structural first-slope balance")
    powers = [B.el(1)]
    for _ in range(14):
        powers.append(powers[-1]*d)
    weight = { (i,j): e*powers[i+2*j-2] for (i,j),e in C.items()
                if (i,j) not in ((0,0),(1,0)) }
    z = [ez() for _ in range(N+1)]
    for k in range(1,N+1):
        Z = T(z)
        powers_z = [tl(1),Z]
        for _ in range(2,k+1):
            powers_z.append(powers_z[-1]*Z)
        t = ez()
        for (i,j), e in weight.items():
            if i+j <= k:
                t = t + e*powers_z[i].a[k-j]
        z[k] = -t
        req(z[k].e <= 94*k-46, "normalized jet exponent cap")
    req(same_e(z[1],d*a**2),"normalized first slope")
    req(same_e(z[2],decode(prev["B2"])),"normalized prior B2")
    G = T((a,) + tuple(d*z[k] for k in range(1,N+1)))
    V = T((B.el(1),d**2) + (ez(),)*(N-1))
    req(all(c.e <= 94*k+1 for k,c in enumerate(G.a)), "actual candidate diagonal exponent cap")
    req(same_e(G.a[1],V.a[1]*a**2),"actual formal tangent")
    return d,G,V


def literal_gate_and_q(G,U,V):
    """Second construction: actual signed exterior columns, gate, then the four undo reads."""
    c0,c1,c2,c3 = B.normalized_columns(G,U,V)
    r0,r1,r2,r3 = B.det3(c1,c2,c3),-B.det3(c0,c2,c3),B.det3(c0,c1,c3),-B.det3(c0,c1,c2)
    gate=r0*r3-r1*r2
    req(zero_window(gate),"literal candidate raw gate is not zero through degree 8")
    def guard(t):
        return t**3*(t-tl(1))**2*(t-tl(2))
    du,dv=guard(U),guard(V)
    cu,cv=G*(tl(3)-U),G*(tl(3)-V)
    s0,s1,s2,s3=r0,G*du*r1,G*dv*r2,G**2*du*dv*r3
    q=(s0,s1+cu*s0,s2+cv*s0,s3+cv*s1+cu*s2+cu*cv*s0)
    req(all(x.a[j].c==B.ZERO for x in q for j in (0,1)),"all four exact qRaw double zeros")
    req(all(c.e<=94*k+38 for x in q for k,c in enumerate(x.a)), "literal qRaw denominator cap")
    return (r0,r1,r2,r3),q


def head(g,u):
    return (tl(2)*g**2*u**2*(u-tl(1)),
            -tl(2)*g*u*(tl(2)*u-tl(1))*(u-tl(2)),
            tl(2)*(u-tl(1))**2*(u-tl(2)),tl(0))


def forms(g,u,x,z):
    h0,h1,h2,h3=head(g,u)
    hop=(-g*h0,h0-g*h1,h1-g*h2,h2)
    clk=(tl(0),h0,h1.times_int(2),h2.times_int(3))
    return hop,tuple(z*b-x*c for b,c in zip(clk,(h0,h1,h2,h3),strict=True))


def middle_pairs(g,u,v,q):
    front=forms(g,u,q[1],q[0])
    rear=forms(g,v,q[2],q[0])
    pairs=((0,0),(1,0),(0,1))
    def table(kind):
        def at(i,j):
            c=MA[i+j+1]
            d=MA[i+j+2]
            return tl(c) if kind==0 else tl((i+1)*d) if kind==1 else tl(d)-g.times_int(c)
        M0=tuple(tuple(at(i,j) for j in range(4)) for i in range(4))
        pushed=tuple(tuple(B.jdot(M0[i],rear[r]) for i in range(4)) for r in (0,1))
        return tuple(B.jdot(front[f],pushed[r]) for r,f in pairs)
    b,k,t=map(table,range(3))
    return ((t[0]*k[1]-t[1]*k[0],t[0]*b[1]-t[1]*b[0]),
            (t[0]*k[2]-t[2]*k[0],t[0]*b[2]-t[2]*b[0]))


def word_forward(g,v,w):
    """Historical divided-monomial left fold paired with literal terminal head."""
    req(len(w)==5,"ordinary historical word length")
    front=[tl(1)]
    for o in w:
        out=[tl(0) for _ in range(len(front)+1)]
        for j,c in enumerate(front):
            if o is None:
                rise,fall=c,g*c
            else:
                x,z=o
                rise,fall=(z*c).times_int(j+1),x*c
            out[j]=out[j]-fall
            out[j+1]=out[j+1]+rise
        front=out
    h=head(g,v)
    right=[]
    for j in range(len(front)):
        right.append(h[0].times_int(MA[j+1])+h[1].times_int(MA[j+2])+h[2].times_int(MA[j+3]))
    return B.jdot(front,right)


def backwards(g,w):
    """Unfactored stock flow followed by signed rear tail; not the left fold."""
    req(len(w) <= 7, "terminal flow degree")
    state=[tl(MA[j+1]) for j in range(len(w)+1)]
    for o in reversed(w):
        if o is None:
            state=[state[j+1]-g*state[j] for j in range(len(state)-1)]
        else:
            x,z=o
            state=[(z*state[j+1]).times_int(j+1)-x*state[j] for j in range(len(state)-1)]
    return state[0]


def stock_word(g,v,w):
    beta=tl(1)+v.times_int(2)-v*v
    feed=v.times_int(4)-beta*(tl(2)-v)
    e=backwards(g,w+[(tl(1)-g-g*v,tl(1)),None])
    o=backwards(g,w+[None,None])
    return -(v.times_int(3)-tl(2)).times_int(2)*e-feed.times_int(2)*o


def ordinary_rows(G,U,V,q):
    p3,p4=middle_pairs(G,U,V,q)
    p=((G*(tl(1)+U),tl(1)),(G*(tl(1)+U.times_int(2)),tl(1)),(q[1],q[0]),
       p3,p4,(q[0]-q[2],q[0]))
    one,two=tl(1),tl(2)
    beta=one+V.times_int(2)-V*V
    feed=V.times_int(4)-beta*(two-V)
    k=V.times_int(3)-two
    s0=(k*(one+V)-feed).times_int(2)
    s1=-(k*(two+V)).times_int(2)+feed.times_int(4)
    s2=k.times_int(2)-feed
    f0=(one+U)*(one+U.times_int(2))
    f1=-two-U.times_int(3)
    eps=U**2
    eps=eps.times_int(12)-two
    R, L, eo = [], [], []
    for i,(j,k2) in enumerate(((1,2),(0,2),(0,1))):
        x,z=p[i]
        T0,Y0=G*z,z-x
        base=[p[j],p[k2],p[3],p[4]]
        er=word_forward(G,V,base+[p[5]])
        orr=word_forward(G,V,base+[None])
        req(same_t(er,stock_word(G,V,[p[5]]+base)),"independent E word")
        req(same_t(orr,stock_word(G,V,base+[None])),"independent O word")
        E=G*z*er
        O=(x*p[5][1]-z*p[5][0])*orr
        D=(-feed.times_int(6)-(beta*s1).times_int(3)-(s2*(beta-one)).times_int(2))*T0+(
            feed.times_int(6)-(s2*(beta+one)).times_int(2))*Y0
        Pr=-(beta*s0).times_int(6)*T0**3+(beta*(s0-s1)).times_int(6)*T0**2*Y0+(
            beta*(s1.times_int(3)-s2.times_int(6)))*T0*Y0**2+(beta*s2).times_int(2)*Y0**3
        Tr=s0*T0**2+s1*T0*Y0+s2*Y0**2
        Be=(beta*feed*T0*O).times_int(6)-D*E
        Ze=(beta*T0*Tr*O).times_int(6)-Pr*E
        F=-f0.times_int(6)*T0**3+(f0-f1).times_int(6)*x*T0**2+(
            f1.times_int(3)-tl(6))*x**2*T0+(x**3).times_int(2)
        A=F*Be
        R.append((A,eps*T0*Ze,eps*Y0*Ze))
        L.append((A,T0,Y0,Ze))
        eo.append((E,O))
    a,b,c=L
    def term(x,y,z):
        return x[0]*y[3]*z[3]*(y[1]*z[2]-z[1]*y[2])
    det=eps**2*((t0:=term(a,b,c))-(t1:=term(b,a,c))+(t2:=term(c,a,b)))
    d0,d1,d2=R
    stock=d0[0]*(d1[1]*d2[2]-d1[2]*d2[1])-d0[1]*(d1[0]*d2[2]-d1[2]*d2[0])+d0[2]*(d1[0]*d2[1]-d1[1]*d2[0])
    req(same_t(det,stock),"independent signed ordinary determinant")
    return det,eo,L,(t0,t1,t2)


def poly(a):
    t=[x%P for x in a]
    while t and t[-1]==0:
        t.pop()
    return t


def psub(a,b):
    return poly((a[j] if j<len(a) else 0)-(b[j] if j<len(b) else 0)
                for j in range(max(len(a),len(b))))


def pmul(a,b):
    if not a or not b:
        return []
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j]+=x*y
    return poly(z)


def pdiv(a,b):
    req(bool(b) and len(a)<=7 and len(b)<=4,"degree-capped modular division")
    c=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        k=len(a)-len(b)
        z=a[-1]*pow(b[-1],-1,P)%P
        c[k]=z
        a=psub(a,[0]*k+[z*y for y in b])
    return poly(c),a


def bezout_head(h):
    req((URES*URES-1-2*URES)%P==0,"oriented opening quadratic")
    c=poly([-(a+URES*b) for a,b in B.CUBIC]+[1])
    x=poly([h.c[2*i]+URES*h.c[2*i+1] for i in range(3)])
    req(len(c)==4 and len(x)<=3 and pow(1470,-1,P)*1470%P==1,"oriented cubic or scale")
    A,D=c,x
    sa,sb=[],[1]
    ta,tb=[1],[]
    steps=0
    while D:
        q,r=pdiv(A,D)
        A,D=D,r
        sa,sb=sb,psub(sa,pmul(q,sb))
        ta,tb=tb,psub(ta,pmul(q,tb))
        steps+=1
        req(steps<=3,"cubic Euclidean bound")
    if len(A)!=1:
        return {"cubic":c,"head_numerator":x,"gcd":A,"steps":steps,"unit":False}
    inv=pow(A[0],-1,P)
    sa,ta=poly(inv*z for z in sa),poly(inv*z for z in ta)
    req(psub(pmul(sa,x),psub([1],pmul(ta,c)))==[],"signed modular Bezout")
    return {"cubic":c,"head_numerator":x,"gcd":[1],"steps":steps,"unit":True,
            "head_multiplier":sa,"cubic_multiplier":ta}


def first_nonzero(s):
    return next((j for j,x in enumerate(s.a) if x.c!=B.ZERO),None)


def serial(s):
    return [B.slot(x) for x in s.a]


def lean_data(G,h):
    z=("module\n\npublic import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01GradedModel\n\n"
       "@[expose] public section\n"
       "namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical\n\n")
    z+="def centerOneI38CandidateHigherDiagonal : Fin 7→A01Scaled := ![\n  "
    z+=",\n  ".join(B.lean_slot(x) for x in G.a[2:])
    z+="]\n\ndef centerOneI38StrippedHeadCandidate : A01Scaled := "+B.lean_slot(h)+"\n"
    return z+"\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical\n"


def main():
    global B,W
    req(len(sys.argv)==3,"usage: exact-i38-witness.py <pinned-checkout> <absent-output>")
    repo,out=map(Path,sys.argv[1:])
    req(repo.is_dir() and not out.exists() and not out.is_symlink(),"fresh output")
    req(not out.resolve().is_relative_to(repo.resolve()),"outside checkout")
    sys.set_int_max_str_digits(41000)
    B,rows,slots,prior,prev=load_inputs(repo)
    B.jl=tl
    d,G,V=weights_and_candidate(rows,prior,prev)
    phase={"candidate_hasse_and_jet_multiplications":B.COUNT["model_mul"]}
    U=const(B.E(B.U))
    R,Q=literal_gate_and_q(G,U,V)
    phase["literal_gate_and_q_multiplications"]=B.COUNT["model_mul"]-phase["candidate_hasse_and_jet_multiplications"]
    W=M+1
    H,eo,L,terms=ordinary_rows(T(G.a[:W]),T(U.a[:W]),T(V.a[:W]),tuple(T(x.a[2:]) for x in Q))
    phase["stripped_row_multiplications"]=B.COUNT["model_mul"]-sum(phase.values())
    mask=[i for i in range(M) if H.a[i].c!=B.ZERO]
    residue=bezout_head(H.a[6]) if not mask else None
    good=not mask and residue["unit"]
    data=lean_data(G,H.a[6]) if good else None
    report={
        "scope":"exact characteristic-zero candidate gate and stripped determinant; separate oriented numerator Bezout",
        "baseline":BASELINE,"generator_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "helper_sha256":HELPER,"previous_b2_sha256":PREVIOUS,
        "inherited_source_pins":B.PINS,"new_source_pins":EXTRA,"input_slots":slots,
        "shape":{"gate_degree":N,"stripped_minor_degree":M,"hashed_hasse_slots":45,"rows":[0,1,2]},
        "scale":"x=1470*a, raw D=C10, V=1+D^2*tau, strip qRaw by tau^2 before minor",
        "raw_D":B.slot(d),"candidate_G":serial(G),"literal_R":[serial(x) for x in R],
        "literal_qRaw":[serial(x) for x in Q],"stripped_minor":serial(H),
        "already_computed_orders":{
            "E_O":[list(map(first_nonzero,x)) for x in eo],
            "A_Q_Y_ZE":[list(map(first_nonzero,x)) for x in L],
            "signed_terms_before_epsilon_squared":list(map(first_nonzero,terms)),
        },
        "low_degrees_nonzero":mask,"oriented_head_check":residue,
        "candidate_data_sha256":sha256(data.encode()).hexdigest() if data is not None else None,
        "arithmetic":B.COUNT,"phase_multiplications":phase,"caps":{"max_power":MAX_EXP,"model_mul":MAX_MUL,"stored_register_bits":MAX_BITS},
    }
    receipt=(json.dumps(report,indent=2,sort_keys=True)+"\n").encode()
    req(len(receipt)<=4*1024**2 and (data is None or len(data.encode())<=512*1024),"output cap")
    out.mkdir()
    (out/"receipt.json").write_bytes(receipt)
    if data is not None:
        (out/"SDIRK8CleanOpeningArchiveVerticalCenter1I38CandidateData.lean").write_bytes(data.encode())
        print("exact gate degree 0–8; stripped minor degree 0–5 zero; degree 6 projected numerator unit")
    else:
        print("scoped stop: exact lower coefficient or oriented degree-six head check failed")


if __name__=="__main__":
    main()
