#!/usr/bin/env python3
"""Exact six-coordinate A01 pilot only. No archived numerical inputs or Lean invocation."""
import ast
from dataclasses import dataclass
from hashlib import sha256
import json
from math import factorial
from pathlib import Path
import re
import sys

SOURCE_DIR = "ai-generated/lean/RKCert/ReviewedNative"
SOURCE_COMMIT = "11310ff05150c2685fd90d7d51feaf71b32418f1"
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
}
P = 1031
U0 = 559
D = 1470
SCALE = 2**46 * 7**4
TENSOR_POWER = 42
MAX_POWER = 45
MAX_BITS = 4096
MAX_CELL_BITS = 160
MAX_EXACT_MUL = 4096
MAX_MOD_X_STEPS = 8170
POW_D = ()
ZERO = (0, 0, 0, 0, 0, 0)
ONE = (1, 0, 0, 0, 0, 0)
U = (0, 1, 0, 0, 0, 0)
X = (0, 0, 1, 0, 0, 0)
# In the basis (1,U) the three lowest-degree coefficients of X^3.
CUBIC_RHS = ()
INDEX = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
OUT_MODULE = "SDIRK8CleanOpeningArchiveVerticalCenter1A01SixData.lean"
COUNTS = {"direct_mul": 0, "stencil_mul": 0, "mod_x_steps": 0, "max_exact_bits": 0}
lane = "direct_mul"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def read_tensor(root):
    checked = {}
    for name, digest in PINS.items():
        file = root / SOURCE_DIR / name
        require(file.is_file() and file.stat().st_size <= 65536, name + ": input size")
        data = file.read_bytes()
        require(sha256(data).hexdigest() == digest, name + ": input SHA")
        checked[name] = data
    assembler = checked["SDIRK8ValuationClockTensor.lean"].decode("utf-8")
    names = "[" + ",".join(f"q{k}" for k in range(19)) + "]"
    require(re.sub(r"\s+", "", assembler).count("defcoefficients:List(ListZP):=" + names) == 1,
            "literal q0..q18 tensor order")
    rows = []
    count = 0
    for k in range(19):
        name = f"SDIRK8ValuationClockP{k:02d}.lean"
        body = checked[name].decode("utf-8")
        marker = f"def q{k} : List ZP:="
        require(body.count(marker) == 1, name + ": unique literal definition")
        raw = body.split(marker, 1)[1].split("\nend ", 1)[0].strip()
        require(re.fullmatch(r"[\[\]0-9,\-\s]+", raw) is not None, name + ": literal only")
        row = ast.literal_eval(raw)
        require(type(row) is list and len(row) == 19-k, name + ": triangular row")
        for f in row:
            require(type(f) is list and len(f) <= TENSOR_POWER+1, name + ": diagonal cap")
            require(all(type(c) is int and abs(c).bit_length() <= MAX_CELL_BITS for c in f),
                    name + ": coefficient cap")
            count += len(f)
        rows.append(row)
    require(sum(map(len, rows)) == 190 and count <= 8170, "total input slot cap")
    return rows, count


def bounded(a):
    b = max((abs(c).bit_length() for c in a), default=0)
    require(b <= MAX_BITS, "integer intermediate bit cap")
    COUNTS["max_exact_bits"] = max(COUNTS["max_exact_bits"], b)
    return tuple(a)


def scalar(a, k):
    return bounded([k*c for c in a])


def add(a, b):
    return bounded([x+y for x, y in zip(a, b, strict=True)])


def accum2(out, i, j, v):
    if j < 2:
        out[i][j] += v
    else:  # U^2=1+2U
        out[i][0] += v
        out[i][1] += 2*v


def mul(a, b):
    COUNTS[lane] += 1
    require(COUNTS["direct_mul"] + COUNTS["stencil_mul"] <= MAX_EXACT_MUL, "exact multiplication cap")
    c = [[0, 0] for _ in range(5)]
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    accum2(c, i//2+j//2, i%2+j%2, x*y)
    bounded([n for z in c for n in z])
    for k in (4, 3):
        high = c[k]
        c[k] = [0, 0]
        for i, row in enumerate(CUBIC_RHS):
            for j, x in enumerate(high):
                for l, y in enumerate(row):
                    accum2(c, k-3+i, j+l, x*y)
        bounded([n for z in c for n in z])
    return bounded(c[0] + c[1] + c[2])


def direct(rows):
    xp = [ONE]
    for _ in range(TENSOR_POWER):
        xp.append(mul(xp[-1], X))

    def atom(cs):
        s = ZERO
        for i, c in enumerate(cs):
            if c:
                s = add(s, scalar(xp[i], c*POW_D[TENSOR_POWER-i]))
        return s, ZERO

    def dual_horner(z, dz, atoms):
        c0 = c1 = ZERO
        for a0, a1 in reversed(atoms):
            c0, c1 = (add(a0, mul(z, c0)),
                      add(a1, add(mul(z, c1), mul(dz, c0))))
        return c0, c1

    plus = add(U, ONE)
    strips = [dual_horner(plus, ONE, [atom(cs) for cs in row]) for row in rows]
    return dual_horner(U, U, strips)[1]


@dataclass(frozen=True, slots=True)
class Scaled:
    # v(x,U) = D^e times the underlying value.
    v: tuple
    e: int = 0

    def __post_init__(self):
        require(0 <= self.e <= MAX_POWER, "stencil degree cap")
        if self.v == ZERO:
            object.__setattr__(self, "e", 0)

    def at(self, n):
        require(self.e <= n <= MAX_POWER, "invalid common denominator power")
        return scalar(self.v, POW_D[n-self.e])

    def __add__(self, other):
        n = max(self.e, other.e)
        return Scaled(add(self.at(n), other.at(n)), n)

    def __neg__(self):
        return Scaled(scalar(self.v, -1), self.e)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if self.v == ZERO or other.v == ZERO:
            return Scaled(ZERO)
        return Scaled(mul(self.v, other.v), self.e+other.e)


def lit(c):
    return Scaled(scalar(ONE, c))


def total(seq):
    return sum(seq, Scaled(ZERO))


def wedge(p, q):
    return tuple(p[i]*q[j]-p[j]*q[i] for i, j in INDEX)


def sparse_e(j):
    return tuple(lit(int(k == j)) for k in range(6))


def contract(p, w):
    return p[0]*w[2]-p[1]*w[1]+p[2]*w[0]


def cross(p, q):
    return (p[0]*q[1]-p[1]*q[0], p[0]*q[2]-p[2]*q[0], p[1]*q[2]-p[2]*q[1])


def cofactor_stencil():
    g, u = Scaled(X, 1), Scaled(U)
    g2, g3 = g*g, g*g*g
    zero, one, two, three, four = map(lit, range(5))
    front_base = (-g3, three*g2, -three*g, one)
    front_l = (g2*(u-one), g*(three-two*u), u-two, zero)
    j = tuple(four*x for x in wedge(front_base, front_l))
    jr = tuple(four*x for x in wedge((-g3, zero, zero, one), (zero, g, -one, zero)))
    a0 = two*g2*u*u*(u-one)
    a1 = -two*g*u*(two*u-one)*(u-two)
    a2 = two*(u-one)*(u-one)*(u-two)
    # Upper wedge of ((t-g) H,H) in order 01,02,03,12,13,23.
    w = (-a0*a0, -a0*a1, -a0*a2, a0*a2-a1*a1, -a1*a2, -a2*a2)
    require(max(z.e for z in j+w+jr) <= 4, "front/rear kernel cap")
    mass = [40320//factorial(k) for k in range(9)]
    bare = [[lit(mass[i+k+1]) for k in range(4)] for i in range(4)]
    hop = [[lit(mass[i+k+2])-g*bare[i][k] for k in range(4)] for i in range(4)]
    mark = [[lit((i+1)*mass[i+k+2]) for k in range(4)] for i in range(4)]
    strict, polar, marked = {}, {}, {}

    def polar_entry(m, i, j, k, l):
        return (m[i][k]*hop[j][l]+hop[i][k]*m[j][l]
                -m[i][l]*hop[j][k]-hop[i][l]*m[j][k])

    for i, j0 in INDEX:
        for k, l in INDEX:
            t = (i, j0, k, l)
            strict[t] = hop[i][k]*hop[j0][l]-hop[i][l]*hop[j0][k]
            polar[t] = polar_entry(bare, i, j0, k, l)
            marked[t] = polar_entry(mark, i, j0, k, l)

    def y(left, right):
        def form(m):
            return total(left[ii] * m[i, j0, k, l] * right[jj]
                         for ii, (i, j0) in enumerate(INDEX)
                         for jj, (k, l) in enumerate(INDEX))
        return form(strict), form(polar), form(marked)

    c0 = y(j, jr)
    c1 = tuple(-v for v in y(w, jr))
    e12, e02 = sparse_e(3), sparse_e(1)
    a, b, ell, m = y(j, e12), y(w, e12), y(j, e02), y(w, e02)
    require(all(v.e <= cap for col in (c0,c1) for v,cap in zip(col,(10,9,9),strict=True)),
            "opening column bound")
    require(all(v.e <= cap for col in (a,b,ell,m) for v,cap in zip(col,(6,5,5),strict=True)),
            "short column bound")
    wp = tuple(x+y for x,y in zip(cross(ell,b),cross(a,m),strict=True))
    da = contract(c0,cross(c1,a))
    db = contract(c0,cross(c1,b))
    e0, e1 = contract(c0,wp), contract(c1,wp)
    require(max(da.e,db.e) <= 24 and max(e0.e,e1.e) <= 20, "four contractions cap")
    return lit(64)*g*(da*e1+db*e0)


MZERO = (0, 0, 0)


def mod_x_step(a,c):
    COUNTS["mod_x_steps"] += 1
    require(COUNTS["mod_x_steps"] <= MAX_MOD_X_STEPS, "modular Horner step cap")
    # c + A*a, with A^3+30*A^2+900*A+904=0.
    return (c-904*a[2]) % P, (a[0]-900*a[2]) % P, (a[1]-30*a[2]) % P


def mod_scale(a, n):
    return tuple(n*x % P for x in a)


def mod_add(a,b):
    return tuple((x+y) % P for x,y in zip(a,b,strict=True))


def modular_indexed(rows):
    require((U0**2-2*U0-1) % P == 0, "oriented clean opening")
    require(D % P == 439 and all(
        (x-439*y) % P == 0 for x,y in zip(
           (111*U0-268,5*(357-147*U0),30*(36*U0-96),D),(904,900,30,1),strict=True)),
        "actual oriented nonmonic cubic vs monic residue")
    ans = MZERO
    for k,row in enumerate(rows):
        for j,cs in enumerate(row):
            t = MZERO
            for c in reversed(cs):
                t = mod_x_step(t,c)
            weight = pow(U0,k,P)*(k*pow(U0+1,j,P) + (j*pow(U0+1,j-1,P) if j else 0))
            ans = mod_add(ans,mod_scale(t,weight))
    return mod_scale(ans,SCALE)


def exact_to_mod(c):
    # Independent of the indexed tensor summation; x maps to D * A.
    require(D % P != 0, "scale is a residue unit")
    d = D % P
    w = SCALE * pow(d,-TENSOR_POWER,P)
    return tuple(w * pow(d,j,P) * (c[2*j] + U0*c[2*j+1]) % P for j in range(3))


def lean_data(c, residue):
    def nc(i):
        return "(" + str(i) + ")" if i < 0 else str(i)
    pairs = ["(" + ",".join(map(nc,c[i:i+2])) + ")" for i in (0,2,4)]
    return ("module\n\n"
            "public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01SixModel\n\n"
            "@[expose] public section\n"
            "namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical\n\n"
            "/-- Candidate for 1470^42 times the unscaled A01, in x=1470*a and u. -/\n"
            "def candidateA01Exact : A01Six := (" + ",".join(pairs) + ")\n"
            "/-- Separate oriented mod-1031 A01 candidate, in a rather than x. -/\n"
            "def candidateA01Mod : List ℤ := [" + ",".join(map(str,residue)) + "]\n\n"
            "end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical\n")


def main():
    global lane, POW_D, CUBIC_RHS
    require(len(sys.argv) == 3, "usage: exact-a01.py <pinned-checkout> <absent-output-dir>")
    root, out = map(Path,sys.argv[1:])
    require(root.is_dir(), "checkout absent")
    require(not out.exists() and not out.is_symlink(), "output directory already exists")
    require(not out.resolve().is_relative_to(root.resolve()), "output must be outside checkout")
    rows, slots = read_tensor(root)
    POW_D = tuple(D**i for i in range(MAX_POWER + 1))
    CUBIC_RHS = ((D**2*268,-D**2*111),(-D*1785,D*735),(2880,-1080))
    answer = direct(rows)
    lane = "stencil_mul"
    other = cofactor_stencil()
    common = max(TENSOR_POWER,other.e)
    require(other.at(common) == scalar(answer,SCALE*POW_D[common-TENSOR_POWER]),
            "exact characteristic-zero signed cofactor stencil mismatch")
    res = modular_indexed(rows)
    require(res == exact_to_mod(answer), "oriented cubic residue projection mismatch")
    data = lean_data(answer,res)
    receipt = {
        "source_commit": SOURCE_COMMIT, "source_pins": PINS,
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "tensor_rows": 19, "tensor_cells": 190, "input_diagonal_slots": slots,
        "exact_scale_power": TENSOR_POWER, "exact_variable": "x=1470*a",
        "exact_unscaled_slots": [str(c) for c in answer],
        "stencil_denominator_power": other.e, "comparison_exponent": common,
        "modulus": [904,900,30,1], "prime": P, "oriented_opening": U0,
        "oriented_A01_candidate": list(res), "counters": COUNTS,
        "limits": {"input_bits": MAX_CELL_BITS, "operation_bits": MAX_BITS,
                   "stencil_power": MAX_POWER, "exact_mul": MAX_EXACT_MUL, "mod_x_steps": MAX_MOD_X_STEPS},
        "data_sha256": sha256(data.encode("utf-8")).hexdigest(),
    }
    out.mkdir()
    (out/OUT_MODULE).write_bytes(data.encode("utf-8"))
    (out/"receipt.json").write_bytes((json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode("utf-8"))
    print("exact model and signed stencil agree in six coordinates; oriented cubic projection independently agrees")


if __name__ == "__main__":
    main()
