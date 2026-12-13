#!/usr/bin/env python3
"""Once-only exact reference, two width-six samples of the literal stock clock.

No Lean, no coefficient beyond time five, no incidence, no finite field.
The two paths use different radical multiplication and different time assembly.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import resource
import signal

SOURCE = Path("ai-generated/lean/RKCert/ReviewedNative")
BASE = "cf951ec01e7e3c6f119caa6ef4c1a2f790673973"
PINS = {
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockDiscBridge.lean": "78edb2456145539a8e7be9ed72cfd704fd20a9a09cba5320dd2847e0f26d76c8",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockFace.lean": "0ccb94aa856cf534dc56b4b9823ab7ac091077b3fc72e6d4cd5c59ec1fe1dd01",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockRescale.lean": "615821c9d2d972a970aefabcfde5dc80c70f230ac896012eca58f8679bbe0299",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockSecondCoefficient.lean": "01f06c0d076e3b02c110740c01a3fab10e959ea9b045750683aadf9945956cc3",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockSecondSkew.lean": "1c180171ca630fa5a09de547d68f4880bad15c0e7133cb8f3da37dfacf5d318f",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockSlotFour.lean": "7ca531486555d43f4978f4874eaa67d41f8e05dcbddce68546c656f637f5549f",
    "SDIRK8ClockTensorNilpotentCut.lean": "2508506ad72e753a2f7452f626efdfc10767c438ccb8ee1737bb049096c4b300",
    "SDIRK8ClockTensorShiftedAccumulator.lean": "140d71bdb74103278f503dbd7195e4340366f3c09feb47e07c2935b739a5c920",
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
    "SDIRK8ValuationClockTensor.lean": "65ee6ccfec62e46611834036ce90bf7d4c9a236ed06a073267f94aa898adf1de"
}
W = 6
ATOM_LIMIT = 190
CLOCK_BITS = 256
END_BITS = 600
NORM_BITS = 2464
SCALAR_LIMIT = 354000
SOURCE_LIMIT = 1500000
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
TAIL = "\n\nend RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource"
ATOM = re.compile(r"\[(\s*-?[0-9]+(?:\s*,\s*-?[0-9]+)*\s*)\]")
NS = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace"
STEM = "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockReference"

def need(ok, detail):
    if not ok:
        raise SystemExit(detail)

def sha(bs):
    return hashlib.sha256(bs).hexdigest()

def read_sources(repo):
    texts = {}
    seen_bytes = 0
    for name, expected in sorted(PINS.items()):
        p = repo / SOURCE / name
        need(p.is_file(), "missing pinned source: " + name)
        seen_bytes += p.stat().st_size
        need(seen_bytes <= SOURCE_LIMIT, "pinned byte cap")
        bs = p.read_bytes()
        need(sha(bs) == expected, "source hash mismatch: " + name)
        texts[name] = bs.decode("utf-8")
    src = texts["SDIRK8ValuationClockTensor.lean"]
    order = "def coefficients : List (List ZP) :=\n  [" + ",".join("q" + str(i) for i in range(19)) + "]"
    need(src.count(order) == 1, "literal tensor order mismatch")
    result = []
    maxdigits = 0
    for i in range(19):
        txt = texts[f"SDIRK8ValuationClockP{i:02}.lean"]
        begin = f"def q{i} : List ZP:="
        need(txt.count(begin) == 1 and txt.count(TAIL) == 1, f"band {i}: anchor mismatch")
        box = txt.split(begin, 1)[1].split(TAIL, 1)[0].strip()
        need(box.startswith("[") and box.endswith("]"), f"band {i}: outer brackets")
        body = box[1:-1]
        matches = list(ATOM.finditer(body))
        need(len(matches) == 19-i, f"band {i}: triangular length")
        at = 0
        row = []
        for j, m in enumerate(matches):
            need(body[at:m.start()].strip() == ("," if j else ""), f"band {i}/{j}: atom separator")
            at = m.end()
            # Keep undecoded trailing text outside the selected six tokens.
            heads = m.group(1).split(",", W)[:W]
            need(len(heads) == W, f"band {i}/{j}: short time prefix")
            lens = [len(s.strip().lstrip("-")) for s in heads]
            maxdigits = max(maxdigits, max(lens))
            need(max(lens) <= 23, f"band {i}/{j}: time-prefix token cap")
            row.append(tuple(int(s) for s in heads))
        need(not body[at:].strip(), f"band {i}: unexpected suffix")
        result.append(tuple(row))
    need(sum(map(len, result)) == ATOM_LIMIT and maxdigits == 23, "literal prefix ledger mismatch")
    return tuple(result), seen_bytes, maxdigits

class Arithmetic:
    def __init__(self):
        self.bits = CLOCK_BITS
        self.phase = "clock"
        self.scalars = 0
        self.radical = 0
        self.shifts = 0
        self.peaks = {}
    def check(self, x):
        w = x.bit_length()
        need(w <= self.bits, self.phase + ": integer register cap")
        self.peaks[self.phase] = max(self.peaks.get(self.phase, 0), w)
        return x
    def I(self, x, y):
        self.scalars += 1
        need(self.scalars <= SCALAR_LIMIT, self.phase + ": scalar product cap")
        return self.check(x*y)
    def add(self, x, y):
        return tuple(self.check(p+q) for p,q in zip(x,y))
    def sub(self, x, y):
        return tuple(self.check(p-q) for p,q in zip(x,y))
    def scale(self, n, x):
        return tuple(self.I(n,p) for p in x)
    def shift(self, n, x):
        need(0 <= n <= 30, self.phase + ": bad power-of-two scale")
        self.shifts += 1
        return tuple(self.check(xi << n) for xi in x)
    def mul_parity(self, x, y):
        self.radical += 1
        z = [0, 0, 0, 0]
        for i, p in enumerate(x):
            for j, q in enumerate(y):
                f = (1,2,3,6)[i & j]
                t = self.I(p,q)
                if f != 1:
                    t = self.I(f,t)
                z[i ^ j] = self.check(z[i ^ j]+t)
        return tuple(z)
    def pair(self, x, y):
        I = self.I
        return (self.check(I(x[0],y[0])+I(2,I(x[1],y[1]))),
                self.check(I(x[0],y[1])+I(x[1],y[0])))
    def mul_tower(self, x, y):
        self.radical += 1
        p, q = self.pair(x[:2],y[:2]), self.pair(x[2:],y[2:])
        r, s = self.pair(x[:2],y[2:]), self.pair(x[2:],y[:2])
        return (self.check(p[0]+self.I(3,q[0])), self.check(p[1]+self.I(3,q[1])),
                self.check(r[0]+s[0]), self.check(r[1]+s[1]))
    def stage(self, name, bits):
        self.phase, self.bits = name, bits
    def affine(self, s, z, mul):
        need(s in (0,1) and len(z) == 3, "affine shape")
        U = (1,1,0,0)
        # z is the literal integral numerator 2V through t^2.
        An = (self.add(self.shift(1,U),z[0]), z[1], z[2])
        Bn = tuple(mul(U,c) for c in z)
        return An, Bn
    def poly_add(self, x, y):
        need(len(x) == len(y) == W, self.phase + ": width mismatch")
        return tuple(self.add(p,q) for p,q in zip(x,y))
    def poly_times3(self, x, y, mul):
        need(len(x) == 3 and len(y) == W, self.phase + ": time product width")
        z = [ZERO]*W
        for i in range(3):
            for j in range(W-i):
                z[i+j] = self.add(z[i+j],mul(x[i],y[j]))
        return tuple(z)

def args_for(s):
    need(s in (0,1), "unsupported sample")
    # V=(3+b)/2+t(27+15b)/2+t^2*s, so these are the three slots of 2V.
    return ((3,0,1,0),(27,0,15,0),(2 if s else 0,0,0,0))

def sample_horner(A, source, sign):
    mul = A.mul_parity
    x, y = A.affine(sign,args_for(sign),mul)
    total = (ZERO,)*W
    for i in range(18,-1,-1):
        row = (ZERO,)*W
        for j in range(len(source[i])-1,-1,-1):
            z = tuple(A.shift(18-i-j,(d,0,0,0)) for d in source[i][j])
            row = A.poly_add(z,A.poly_times3(x,row,mul))
        total = A.poly_add(row,A.poly_times3(y,total,mul))
    need(all(t == ZERO for t in total[:5]), f"sample {sign}: nonzero slot below five")
    return total[5]

def sample_weighted(A, source, sign):
    mul = A.mul_tower
    x, y = A.affine(sign,args_for(sign),mul)
    xp, yp = [(ONE,)+(ZERO,)*(W-1)], [(ONE,)+(ZERO,)*(W-1)]
    for _ in range(18):
        xp.append(A.poly_times3(x,xp[-1],mul))
        yp.append(A.poly_times3(y,yp[-1],mul))
    total = ZERO
    for i, row in enumerate(source):
        for j, diag in enumerate(row):
            for k in range(W):
                d, val = 5-k, ZERO
                for n in range(d+1):
                    val = A.add(val,mul(xp[j][n],yp[i][d-n]))
                total = A.add(total,A.shift(18-i-j,A.scale(diag[k],val)))
    return total

def delta(A, h0, h1):
    A.stage("delta",END_BITS)
    u = (544,-384,0,0)
    raw_a = A.mul_parity(A.mul_parity(u,A.mul_parity(u,u)),(180,0,108,0))
    aa = A.shift(18,A.scale(192,raw_a))
    bb = A.sub(A.shift(24,A.sub(h1,h0)),aa)
    cc = A.shift(24,h0)
    return A.sub(A.mul_parity(bb,bb),A.shift(2,A.mul_parity(aa,cc)))

def norm(A, x):
    A.stage("norm",NORM_BITS)
    I = A.I
    r,s,t,v = x
    u = A.check(I(r,r)+I(3,I(t,t))-I(2,A.check(I(s,s)+I(3,I(v,v)))))
    w = A.check(I(2,I(r,t))-I(4,I(s,v)))
    n = A.check(I(u,u)-I(3,I(w,w)))
    a = x
    for xa, xb in ((-1,1),(1,-1),(-1,-1)):
        # Signed conjugates. Signs are selected, never approximated.
        b = (r,s if xa == 1 else -s,t if xb == 1 else -t,v if xa == xb else -v)
        a = A.mul_tower(a,b)
    need(a==(n,0,0,0) and n!=0, "exact norm disagreement or zero")
    return n

def emit(repo,out):
    need(not out.exists() and not out.is_symlink(), "output must not exist")
    source, bytes_seen, input_digits = read_sources(repo)
    A = Arithmetic()
    A.stage("horner",CLOCK_BITS)
    h = tuple(sample_horner(A,source,k) for k in (0,1))
    need((A.radical,A.scalars)==(6276,144348), "fixed Horner operation ledger mismatch")
    A.stage("weighted",CLOCK_BITS)
    h2 = tuple(sample_weighted(A,source,k) for k in (0,1))
    need((A.radical,A.scalars)==(15342,352920), "fixed weighted operation ledger mismatch")
    need(h == h2, "independent coefficient five mismatch")
    y = delta(A,*h)
    N = norm(A,y)
    need((A.radical,A.scalars) == (15350,353119), "fixed discriminant/Norm product ledger mismatch")
    sign = 1 if N > 0 else -1

    def lit(vec):
        return "⟨" + ",".join(map(str,vec)) + "⟩"
    data = ("module\n\n"
        f"public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockDiscBridge\n\n"
        f"@[expose] public section\nnamespace {NS}\n\n"
        f"def quadraticDoubleRefZero : QuadraticDoubleZ4 := {lit(h[0])}\n"
        f"def quadraticDoubleRefOne : QuadraticDoubleZ4 := {lit(h[1])}\n\n"
        f"end {NS}\n").encode()
    expr = "(quadraticDoubleDiscNumerator quadraticDoubleRefZero quadraticDoubleRefOne).norm"
    sign_type = f"(0:ℤ) < {expr}" if sign > 0 else f"{expr} < (0:ℤ)"
    nonzero = "ne_of_gt" if sign > 0 else "ne_of_lt"
    checked = ("module\n\n"
        f"public import RKCert.ReviewedNative.{STEM}Data\n\n"
        f"@[expose] public section\nnamespace {NS}\n\n"
        f"theorem quadratic_double_reference_norm_signed : {sign_type} := by decide\n\n"
        f"theorem quadratic_double_reference_norm_ne_zero : {expr} ≠ 0 :=\n"
        f"  {nonzero} quadratic_double_reference_norm_signed\n\nend {NS}\n").encode()
    dn, cn = STEM+"Data.lean", STEM+"NormChecked.lean"
    order = f"{sha(data)}  {dn}\n{sha(checked)}  {cn}\n".encode()
    receipt = {
        "scope":"Exact two sample coefficient-five reference only. No stock sample equality, no incidence.",
        "base":BASE, "sample_slopes":[0,1], "retained_time":[0,1,2,3,4,5],
        "stock_denominator_exponent":18, "discriminant_scale_exponent":42,
        "limb_order":["1","a","b","a*b"], "input_atom_count":ATOM_LIMIT, "max_prefix_decimal_digits":input_digits,
        "input_pinned_bytes":bytes_seen, "generator_sha256":sha(Path(__file__).read_bytes()), "source_pins":PINS,
        "scalar_multiplies":A.scalars, "radical_products":A.radical, "dyadic_vector_shifts":A.shifts,
        "register_peaks":A.peaks, "packed_multiplies":0, "exact_divisions":0,
        "sample_zero":h[0], "sample_one":h[1], "delta_integer_limbs":y,
        "norm":N, "norm_sign":sign, "norm_nonzero":True,
        "data_sha256":sha(data), "norm_stock_pilot_sha256":sha(checked), "order_sha256":sha(order)
    }
    payload = (json.dumps(receipt, sort_keys=True, indent=2)+"\n").encode()
    need(len(payload)+len(data)+len(checked)+len(order)<=22000, "output byte cap")
    out.mkdir(exist_ok=False)
    (out/dn).write_bytes(data)
    (out/cn).write_bytes(checked)
    (out/"ORDER").write_bytes(order)
    (out/"receipt.json").write_bytes(payload)
    print(f"exact two-sample replay PASS; receipt {sha(payload)}; scalar {A.scalars}; norm sign {sign}")

def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    resource.setrlimit(resource.RLIMIT_AS,(256*1024*1024,)*2)
    resource.setrlimit(resource.RLIMIT_CPU,(20,20))
    def alarm(_sig,_frame):
        raise SystemExit("20s wall-clock cap")
    signal.signal(signal.SIGALRM,alarm)
    signal.setitimer(signal.ITIMER_REAL,20.0)
    emit(args.repo.resolve(),args.out.absolute())

if __name__ == "__main__":
    main()
