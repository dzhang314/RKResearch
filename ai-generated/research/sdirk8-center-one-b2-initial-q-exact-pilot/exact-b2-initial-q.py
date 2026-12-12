#!/usr/bin/env python3
"""Exact C1 B2 and initial qRaw variations. No row, omitted minor, or residue arithmetic."""
import ast
from dataclasses import dataclass
from hashlib import sha256
import json
from math import comb, factorial
from pathlib import Path
import re
import sys

SOURCE = "ai-generated/lean/RKCert/ReviewedNative"
BASELINE = "68f7cbda8b57fcca669a2ab4b01c86469396154f"
A01_PATH = "ai-generated/research/sdirk8-center-one-a01-exact-pilot/receipt.json"
A01_SHA = "d062f8d6526e15823037089ae73f92bf8bf8522ca94b30c32b896cf2d091db29"
PINS = {
    "SDIRK8ValuationClockTensor.lean": "65ee6ccfec62e46611834036ce90bf7d4c9a236ed06a073267f94aa898adf1de",
    "SDIRK8ClockKroneckerTensor.lean": "24b08c25da1bd2295921d8b9d37d11cf1b2c7297890d3da97384968d2940f6bc",
    "SDIRK8CleanOpeningArchiveRawGateTensorPolynomial.lean": "5cd872ffbd0226ede9fd6ecec97f9a1d7cf68c604ea26f2b69efa21482c5198a",
    "SDIRK8CleanOpeningArchiveHistoricalExactFits.lean": "546c66f1428e60999844b8cba8336d73dfe73a9899adf2fe4d49dcbf656d95da",
    "SDIRK8CleanOpeningArchiveVerticalCenter1MomentCofactors.lean": "142c438e178762b5a01f25734ac1c2cc107dfade24e88048a8812f2dbe8b863e",
    "SDIRK8CleanOpeningArchiveVerticalCenter1CubicLift.lean": "f9a9c030d347cbc228fc7718d29fe54f5eb807e08b8cd9134b48f63a77914481",
    "SDIRK8ValuationClockP00.lean": "e450c36a068fb4bef968f4335fa045025f123cb6733e93dc1dcaf9b2344dfc6a",
    "SDIRK8ValuationClockP01.lean": "3d2d34022ebc45d4d842039f1d6b26e2e572d47914127fdedcd25de059ed6f7a",
    "SDIRK8ValuationClockP02.lean": "d1da8ad9b5dd2d190d3096b262b4e9cfec01f65b7111ea652d09229300eb3f9b",
    "SDIRK8ValuationClockP03.lean": "9a0d953572b881c2e0ef69f131178bba8d37c8bc4ee462a582c2736d877e2e04",
    "SDIRK8ValuationClockP04.lean": "fff1fd8ff966fbea821e180704033c2b8ab200120e549435dd896b0c0bf3315a",
    "SDIRK8ValuationClockP05.lean": "8114d3ec2ba15a318b6708b87fc7bfda882e2c4d373d72a5406079a87ac7fa90",
    "SDIRK8ValuationClockP06.lean": "797ba4171acded642d1ba1d2243f6a61e4a7c113edde0929b70057bfd22e90aa",
    "SDIRK8ValuationClockP07.lean": "7accf3df20fbe0838d322425fb9b81f9c93496e2a0e374c6f929e95dca1b4ff9",
    "SDIRK8ValuationClockP08.lean": "a027e6720d1b5e2e9fc13d30c3ac7df0edc574d23ed1b1d8a725ea43238133fd",
    "SDIRK8ValuationClockP09.lean": "5d6a9b68b4d05dfa5372b8128a205f7993b7ea5b77463cd12e2be70ec5854a6e",
    "SDIRK8ValuationClockP10.lean": "b5342c30040822715fea24a6edbed28b12ecffb26739192f9ecbb0639ca15fc0",
    "SDIRK8ValuationClockP11.lean": "7b4735bce4387d2b41f63761e0d5c761633426f6fcaeee4c2e38c7bf673bb20f",
    "SDIRK8ValuationClockP12.lean": "416a90e3e8ac4f80f379b7296740282ccc67b225af7f715bff5edfd52090b4c8",
    "SDIRK8ValuationClockP13.lean": "0d33139973989e168e66cd6dac4fe9ce0e8b6be3e917dda1ec0553625ed66dc3",
    "SDIRK8ValuationClockP14.lean": "7897ef30fdb63cf2d2d6b8acc70ed611ef81da211b3b71015fcec9f722bd92bf",
    "SDIRK8ValuationClockP15.lean": "05050ba16a8128b6ef2aba1fa8e92f2e552a7f2bd02ac01dae795405c85bcc93",
    "SDIRK8ValuationClockP16.lean": "700a1fb652fd113e878c737648aa114307b74a6f4f577bff38ecae8af67f30a3",
    "SDIRK8ValuationClockP17.lean": "3d421460eeb45f4586a8dc2693aaf1a169b19a80b0c37d3c5a58ca22432da343",
    "SDIRK8ValuationClockP18.lean": "0ff4106abef02ca7895b17e6b67d7088953d00c3c515e8ae71f637255b3bcea8",
    "SDIRK8CleanOpeningArchiveVerticalCenter1A01Direct.lean": "dd44347255b207fc6bff41ad9a495bb7178b354db3a52d49c6816c080f97e9ea",
    "SDIRK8CleanOpeningArchiveVerticalCenter1A01ProductRule.lean": "f9da4471bd09dddb04f94879215af7d623e4c0cb03a580dfbc26cf97f76fcb7a",
    "SDIRK8CleanOpeningArchiveVerticalCenter1TensorFactor.lean": "31ad2fa8d4e5893d4ff88dc7ed1891e553e8574fa185df8e55086747bc36f4c2",
    "SDIRK8CleanOpeningArchiveVerticalCenter1SparseRear.lean": "ffb990847311f3922c17193c6c25c49c3b3899eace52bd09effddb4cd03bb6b5",
    "SDIRK8CleanOpeningArchiveRawReducedPhysical.lean": "c1571311b3286362457b929aa4436aa1a0a4caa684e6b4f2bc4e33b303d44a9f",
    "SDIRK8CleanOpeningArchiveQ0Factor.lean": "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
    "SDIRK8CleanOpeningArchiveFrontExterior.lean": "2aba0a90c526630bfd5d61489bf17743f14f47ca2978415fec4c4099d94e93e5",
    "SDIRK8CleanOpeningArchiveExteriorPencil.lean": "1e314aece02ccdcaa8480bb784a5430d7fe290742ff17a61278fff0aa1715c85",
    "SDIRK8CleanOpeningArchiveNormalizedColumns.lean": "dc6ca2af1868e29ae2d0e3edc6926434f39c90315ae49eed0a3a207fd7b83830",
    "PolynomialFourColumnGuard.lean": "b2c374816b305e4b0b1c189a5a40b68edb2656eec9bcc4bc2dfcd073096059a6",
    "SmallProjectiveCubicCut.lean": "be4e5a9d632aed3ab96b3f7db18a5b9b0181c6940e7060ab9d9f23bc3fb96fb8",
    "GradedIntegralWord.lean": "43bb9d8aa1acd82ac84b689f9fe6d0731f27d77d26f546563d0b944f9da24b9e",
    "IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    "ThreeBilinearSegre.lean": "b8f68398dd605f64c9fb8861f077b90b5233190da2a656792bae1f08cf8664fe",
    "SDIRK8CleanOpeningArchiveVerticalCenter1A01ReflectedCheck.lean": "afa254ce610a2a635ef7fcc15a467ecfdb7d3b7efc70362b304881bf2b006c43",
    "SDIRK8CleanOpeningArchiveVerticalCenter1A01PairProjection.lean": "6f91a3783c9a69ed5db090513f83254f77167b3781754af84eea6d092fbcc968",
    "SDIRK8CleanOpeningArchiveVerticalCenter1A01PathSlope.lean": "2442f011ac449ba96d0e98ab9ef609417bca8342c4d7232a19050fb09b6a57dc",
    "ValuationWeightedGateNormalization.lean": "867afe8fa82dd9c5f471ab97c6a64512537d5386de9cdedbb1ab88cbd8647c45",
    "ValuationMonicBivariateJet.lean": "4a3dff0768074888687260b6c14be64a31a6a45efe757e339fd5ced2004d1aa2",
    "ValuationWeightedGateFiniteJet.lean": "bf91f836e42ff05f6c378b79229fe0e01327f80428b4e46818d4b76e90a35e97",
}
D = 1470
K = 2**46 * 7**4
MAX_D_POWER = 142
MAX_BITS = 8192
MAX_MUL = 4096
A01_SCALE = 42
ZERO = (0,0,0,0,0,0)
ONE = (1,0,0,0,0,0)
U = (0,1,0,0,0,0)
X = (0,0,1,0,0,0)
POW = ()
CUBIC = ()
COUNT = {"model_mul": 0, "register_bits": 0, "max_power": 0}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def checked(file, pin, maximum):
    require(file.is_file() and file.stat().st_size <= maximum, f"{file.name}: size")
    data = file.read_bytes()
    require(sha256(data).hexdigest() == pin, f"{file.name}: SHA")
    return data


def input_rows(repo):
    old = json.loads(checked(repo/A01_PATH,A01_SHA,65536))
    require(old["exact_scale_power"] == 42 and old["exact_variable"] == "x=1470*a",
            "previous exact variable and scale")
    require(all(PINS.get(f) == h for f,h in old["source_pins"].items()),
            "previous canonical manifest")
    data = {f:checked(repo/SOURCE/f,h,65536) for f,h in PINS.items()}
    names = "[" + ",".join(f"q{k}" for k in range(19)) + "]"
    require(re.sub(r"\s+","",data["SDIRK8ValuationClockTensor.lean"].decode("utf-8"))
            .count("defcoefficients:List(ListZP):="+names) == 1, "literal tensor row order")
    rows, slots = [], 0
    for k in range(19):
        name = f"SDIRK8ValuationClockP{k:02d}.lean"
        raw = data[name].decode("utf-8")
        mark = f"def q{k} : List ZP:="
        require(raw.count(mark) == 1, f"{name}: unique row")
        body = raw.split(mark,1)[1].split("\nend ",1)[0].strip()
        require(re.fullmatch(r"[\[\]0-9,\-\s]+",body) is not None, f"{name}: literal")
        row = ast.literal_eval(body)
        require(type(row) is list and len(row)==19-k, f"{name}: triangular row")
        for coeffs in row:
            require(type(coeffs) is list and len(coeffs) <= 43, f"{name}: degree")
            require(all(type(c) is int and abs(c).bit_length() <= 160 for c in coeffs),
                    f"{name}: coefficient cap")
            slots += len(coeffs)
        rows.append(row)
    require(slots <= 8170 and sum(map(len,rows)) == 190, "total slots")
    exact = tuple(int(v) for v in old["exact_unscaled_slots"])
    require(len(exact) == 6 and all(abs(v).bit_length() <= 1024 for v in exact),
            "prior exact candidate size")
    return rows,slots,exact


def vals(x):
    b = max((abs(c).bit_length() for c in x), default=0)
    require(b <= MAX_BITS, "stored register cap")
    COUNT["register_bits"] = max(COUNT["register_bits"],b)
    return tuple(x)


def vadd(a,b):
    return vals([x+y for x,y in zip(a,b,strict=True)])


def vscale(a,k):
    return vals([x*k for x in a])


def acc(tab,i,j,c):
    if j < 2:
        tab[i][j] += c
    else:
        tab[i][0] += c
        tab[i][1] += 2*c


def vmul(a,b):
    COUNT["model_mul"] += 1
    require(COUNT["model_mul"] <= MAX_MUL, "model multiplication cap")
    tab = [[0,0] for _ in range(5)]
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:
                    acc(tab,i//2+j//2,i%2+j%2,x*y)
    vals([v for row in tab for v in row])
    for m in (4,3):
        high = tab[m]
        tab[m] = [0,0]
        for i,c in enumerate(CUBIC):
            for j,x in enumerate(high):
                for k,y in enumerate(c):
                    acc(tab,m-3+i,j+k,x*y)
        vals([v for row in tab for v in row])
    return vals(tab[0]+tab[1]+tab[2])


@dataclass(frozen=True,slots=True)
class E:
    c: tuple
    e: int = 0

    def __post_init__(self):
        if self.c == ZERO:
            object.__setattr__(self,"e",0)
        require(0 <= self.e <= MAX_D_POWER, "integer scale power cap")
        COUNT["max_power"] = max(COUNT["max_power"],self.e)

    def at(self,e):
        require(self.e <= e <= MAX_D_POWER, "common scale exponent")
        return vscale(self.c,POW[e-self.e])

    def __add__(self,y):
        e = max(self.e,y.e)
        return E(vadd(self.at(e),y.at(e)),e)

    def __neg__(self):
        return E(vscale(self.c,-1),self.e)

    def __sub__(self,y):
        return self+(-y)

    def __mul__(self,y):
        if self.c == ZERO or y.c == ZERO:
            return E(ZERO)
        return E(vmul(self.c,y.c),self.e+y.e)

    def __pow__(self,n):
        require(0 <= n <= 6,"small E power")
        t = E(ONE)
        for _ in range(n):
            t = t*self
        return t


def el(k):
    return E(vscale(ONE,k))


def qmul(a,b):
    z = a[1]*b[1]
    return a[0]*b[0]+z,a[0]*b[1]+a[1]*b[0]+2*z


def qpowers(a):
    p = [(1,0)]
    for _ in range(18):
        p.append(qmul(a,p[-1]))
    return p


def mixed_slots(rows):
    xpow = [ONE]
    for _ in range(42):
        xpow.append(vmul(xpow[-1],X))
    up = qpowers((0,1))
    vp = qpowers((1,1))
    keys = ((0,0),(1,0),(0,1),(2,0),(1,1),(0,2))
    ans = {key:E(ZERO) for key in keys}
    for k,row in enumerate(rows):
        for j,cs in enumerate(row):
            H = []
            for r in range(3):
                a = ZERO
                for i in range(r,len(cs)):
                    if cs[i]:
                        a = vadd(a,vscale(xpow[i-r],cs[i]*comb(i,r)*POW[42-i]))
                H.append(E(a,42-r))
            W = []
            for r in range(3):
                t = [0,0]
                for b in range(r+1):
                    if b <= j and r-b <= k:
                        z = qmul(up[k],vp[j-b])
                        m = comb(j,b)*comb(k,r-b)
                        t[0] += z[0]*m
                        t[1] += z[1]*m
                W.append(E(vals(t+[0,0,0,0])))
            for i,r in keys:
                ans[i,r] = ans[i,r]+H[i]*W[r]
    return ans


def equal(x,y,cap):
    e=max(x.e,y.e)
    require(e<=cap,"comparison exponent cap")
    return x.at(e)==y.at(e)


@dataclass(frozen=True,slots=True)
class J:
    v: E
    d: E

    def __add__(self,y):
        return J(self.v+y.v,self.d+y.d)

    def __neg__(self):
        return J(-self.v,-self.d)

    def __sub__(self,y):
        return self+(-y)

    def __mul__(self,y):
        return J(self.v*y.v,self.v*y.d+self.d*y.v)

    def __pow__(self,n):
        require(0 <= n <= 3,"small J power")
        r = jl(1)
        for _ in range(n):
            r=r*self
        return r


def jl(k):
    return J(el(k),E(ZERO))


def jdot(a,b):
    ans=jl(0)
    for x,y in zip(a,b,strict=True):
        ans=ans+x*y
    return ans


def make_views(g,t):
    zero,one,two,three=map(jl,range(4))
    g2,g3=g**2,g**3
    h0=two*g2*t*t*(t-one)
    h1=-two*g*t*(two*t-one)*(t-two)
    h2=two*(t-one)*(t-one)*(t-two)
    jv=((-g3,three*g2,-three*g,one),(g2*(t-one),g*(three-two*t),t-two,zero))
    wv=((-g*h0,h0-g*h1,h1-g*h2,h2),(h0,h1,h2,zero))
    return jv,wv


def normalized_columns(g,u,v):
    mass=[40320//factorial(i) for i in range(9)]
    bare=[[jl(mass[i+j+1]) for j in range(4)] for i in range(4)]
    hop=[[jl(mass[i+j+2])-g*bare[i][j] for j in range(4)] for i in range(4)]
    mark=[[jl((i+1)*mass[i+j+2]) for j in range(4)] for i in range(4)]
    bank = [tuple(tuple(tuple(jdot(f,(word[i][j] for i in range(4))) for j in range(4))
                        for f in front) for word in (bare,hop,mark))
            for front in make_views(g,u)]
    jv,wv=make_views(g,v)

    def column(front,back,sign):
        a,t,c=[tuple(tuple(jdot(rear,p) for p in projected) for rear in back)
               for projected in bank[front]]
        def polar(z):
            return z[0][0]*t[1][1]+t[0][0]*z[1][1]-z[0][1]*t[1][0]-t[0][1]*z[1][0]
        return tuple(jl(sign)*y for y in (t[0][0]*t[1][1]-t[0][1]*t[1][0],polar(a),polar(c)))

    return column(0,jv,16),column(1,jv,-4),column(0,wv,-4),column(1,wv,1)


def det3(x,y,z):
    return x[0]*(y[1]*z[2]-y[2]*z[1])-y[0]*(x[1]*z[2]-x[2]*z[1])+z[0]*(x[1]*y[2]-x[2]*y[1])


def tighten(a,cap):
    if a.e <= cap:
        return a
    k=POW[a.e-cap]
    require(all(x%k==0 for x in a.c),"integral padding at the literal wedge bound")
    return E(vals([x//k for x in a.c]),cap)


def initial_q(g,u,v):
    c0,c1,c2,c3=normalized_columns(g,u,v)
    r0,r1,r2,r3=(det3(c1,c2,c3),-det3(c0,c2,c3),det3(c0,c1,c3),-det3(c0,c1,c2))
    require(r0.v.c == ZERO and r1.v.c == ZERO,"exact centered cofactor vanish")
    gate=r0*r3-r1*r2
    require(gate.v.c == ZERO and gate.d.c == ZERO,"actual first path raw gate")
    def guard(t): return t**3*(t-jl(1))**2*(t-jl(2))
    du,dv=guard(u),guard(v)
    require(dv.v.c == ZERO and dv.d.c == ZERO,"double rear guard")
    cu,cv=g*(jl(3)-u),g*(jl(3)-v)
    s0,s1,s2,s3=r0,g*du*r1,g*dv*r2,g**2*du*dv*r3
    q=(s0,s1+cu*s0,s2+cv*s0,s3+cv*s1+cu*s2+cu*cv*s0)
    require(all(a.v.c == ZERO for a in q),"opening clock starts")
    # The pair evaluator can retain padding that the degree-four upper wedges
    # cancel. Remove it only after checking every coordinate for exact division.
    first=tuple(tighten(x.d,c) for x,c in zip(q,(122,123,123,124),strict=True))
    two_g=el(2)*g.v
    require(equal(first[2],two_g*first[0],124) and equal(first[3],two_g*first[1],124),
            "literal double-rear-guard transport")
    return first


def slot(a):
    return {"exponent":a.e,"numerator":[str(z) for z in a.c]}


def lean_slot(a):
    v=[f"({x})" if x<0 else str(x) for x in a.c]
    return f"⟨(({v[0]},{v[1]}),({v[2]},{v[3]}),({v[4]},{v[5]})),{a.e}⟩"


def output_lean(c10,c01,c20,c11,c02,b2,q):
    txt=("module\n\n"
         "public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01GradedModel\n\n"
         "@[expose] public section\n"
         "namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical\n\n"
         "/-- Candidate data only, in x=1470*a and u. -/\n")
    for name,x in zip(("C10","C01","C20","C11","C02","B2"),(c10,c01,c20,c11,c02,b2),strict=True):
        txt+=f"def centerOneRawJet{name}Candidate : A01Scaled := {lean_slot(x)}\n"
    txt+="def centerOneQRawInitialSlopeCandidate : Fin 4→A01Scaled := !["+",".join(map(lean_slot,q))+"]\n"
    return txt+"\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical\n"


def main():
    global POW,CUBIC
    require(len(sys.argv)==3,"usage: exact-b2-initial-q.py <pinned-checkout> <absent-output>")
    repo,out=map(Path,sys.argv[1:])
    require(repo.is_dir() and not out.exists() and not out.is_symlink(),"checkout/output preflight")
    require(not out.resolve().is_relative_to(repo.resolve()),"output outside checkout")
    rows,slots,old=input_rows(repo)
    POW=tuple(D**n for n in range(MAX_D_POWER+1))
    CUBIC=((D**2*268,-D**2*111),(-D*1785,D*735),(2880,-1080))
    S=mixed_slots(rows)
    require(S[0,0].c==ZERO,"exact cubic gate zero")
    require(S[0,1].at(42)==old,"prior exact A01")
    a=E(X,1)
    k6=el(K)*a**6
    k5=el(6*K)*a**5
    C10 = k6*S[1,0]
    C01 = k6*S[0,1]
    C20 = k6*S[2,0]+k5*S[1,0]
    C11 = k6*S[1,1]+k5*S[0,1]
    C02 = k6*S[0,2]
    caps=(47,48,46,47,48)
    require(all(z.e<=cap for z,cap in zip((C10,C01,C20,C11,C02),caps,strict=True)),
            "fixed raw Hasse caps")
    B1=-C01
    B2=-(C20*B1**2+C10*C11*B1+C10**2*C02)
    smallB1=-S[0,1]
    smallD=S[1,0]
    smallB2=-(S[2,0]*smallB1**2+smallD*S[1,1]*smallB1+smallD**2*S[0,2])
    require(equal(B2,k6**3*smallB2,142),"independent g^6 factor check")
    gp,vp=C10*B1,C10**2
    require(gp.e <= 95 and vp.e <= 94,"weighted clock slope caps")
    q=initial_q(J(a,gp),J(E(U),E(ZERO)),J(E(ONE),vp))
    require(all(a.e<=124 for a in q),"initial qRaw bound")
    nonzero=[a.c != ZERO for a in q]
    data=output_lean(C10,C01,C20,C11,C02,B2,q)
    report={
      "baseline":BASELINE,"source_pins":PINS,"prior_a01_sha256":A01_SHA,
      "generator_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
      "data_sha256":sha256(data.encode()).hexdigest(),
      "input_slots":slots,"clock_normalization":"raw D=C10; eta=D^2*tau",
      "mixed_raw":{n:slot(x) for n,x in zip(("C10","C01","C20","C11","C02"),
                                               (C10,C01,C20,C11,C02),strict=True)},
      "B2":slot(B2),"qraw_first":[slot(x) for x in q],"qraw_nonzero":nonzero,
      "next_cut_route":"per-node row windows" if any(nonzero) else "uniform degree-16 bound",
      "counters":COUNT,"limits":{"model_mul":MAX_MUL,"register_bits":MAX_BITS,"power":MAX_D_POWER},
    }
    out.mkdir()
    (out/"SDIRK8CleanOpeningArchiveVerticalCenter1B2InitialQData.lean").write_bytes(data.encode())
    (out/"receipt.json").write_bytes((json.dumps(report,indent=2,sort_keys=True)+"\n").encode())
    print("exact B2 and initial literal qRaw; nonzero flags " + ",".join(str(int(x)) for x in nonzero))


if __name__ == "__main__":
    main()
