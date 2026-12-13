#!/usr/bin/env python3
"""One W=0 ShortDeck slot-3 x core, radical limb 1 only.

Two scaled 15-slot dot operands are fixtures, not proved tape equalities.
Compute no new v power and no other output coordinate. The second path
uses the literal clock cells with a doubled front read. No Lean is run.
"""
import argparse
import ast
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
SEL = "w0-i3-middle-left-x-one"
MODULE = NS + "W0I3MiddleLeftOneData"
HELPER = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py"
HELPER_RECEIPT = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/GradedIntegralWord.lean": "43bb9d8aa1acd82ac84b689f9fe6d0731f27d77d26f546563d0b944f9da24b9e",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPackedExprEquality.lean": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyPacking.lean": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveCells.lean": "05cba956ce1ff46dd4d317ccb93c128cc783514d4eec19edd11e5f5944abdca7",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveCofactorScaling.lean": "01cffce57221904059587e1bcecfaca1e0fe8a8a9bae0e3ec352dbead25c9d11",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveFrontExterior.lean": "2aba0a90c526630bfd5d61489bf17743f14f47ca2978415fec4c4099d94e93e5",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftFactor.lean": "4a9bde6e7f5b007e9f95148994e1e83c0424ad8e92699a372745e6fe97cfe8c4",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftMap.lean": "4b1b43cd1e77467a1e13701611ebc783c06db27496a44c430586f013bc46baa0",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral.lean": "90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticR0ClockPolarBank.lean": "fb5cf0a0c4815218939dbcb8fa75e785064f436edd2a75daedcb411d0f3ee2a4",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticSharedExteriorPowers.lean": "5d870a8f3b73908c57993503d1e7a93b72bc5f8a852517329ec2a8d86ffc914f",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData.lean": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit.lean": "617de66bb20c7c8847e9fd3773acf448f33634bdf0d73ffe487cc9d7ace57d32",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Cube.lean": "57a0aba3039ac37bb498cd180dc682f83534075b00ca0e8eeb7d27fff18c812b",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftIngress.lean": "32d77da6d075f606309372d712962e874f64f0c16055beafb5754550625fcb47",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftLimbOne.lean": "4de6df751fbaee50676077580bb841aecd99db4f274c2e8fffcb1a17ac8b564b",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3ShortCut.lean": "d535936fb29ade84e4846749a2bc14947b6c351419615e06f9ec18a8908f34fa",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank.lean": "56ea9243a3a9735f791fa67da6b50f77cc105e4bc7ba4684d360d9265b5e243e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power4.lean": "68927236590d83503b5d31523800c210d6bda96444da7472423fe2a09bbdc8cd",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power5.lean": "3e7641675adb43e7c0de73929c2e21f269cc24d181bc9fcb985a41e5050ffaa2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power6.lean": "35fe21de17849896179610a7c3d00ced1b311b7c0f205cde74c3a30fd1640f22",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CommonTargetRead.lean": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DenominatorPalette.lean": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne.lean": "dc43fb2222ea8d476545eab6d012089a078f4a4864e67b4b7028a015ad72bb63",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetPalette.lean": "1a913d8358093718a44ded270fe4529e5d7b7619abf09c389b13e689a8895b97",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetRead.lean": "0723bad73b8f195980fc6cdb0a3d75c7822f8a7111c4f62bebf34db214c06312",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Square.lean": "b983537fc9cda416483885c30d87dd770fafc60e93f49af7fa4746c978f98f93",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput.lean": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveQ0Factor.lean": "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py": "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json": "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4"
}
CAPS = {
    "file_bytes": 131072, "input_bytes": 524288, "output_bytes": 98304,
    "scalar_products": 72000, "scalar_bits": 2304, "exact_divisions": 64,
    "packed_products": 279, "packed_bits": 65536,
}
OBS = {"scalar_products": 0, "scalar_bits": 0, "exact_divisions": 0,
       "packed_products": 0, "packed_bits": 0}
N, RAW, IND, RADIX_BITS = 15, 29, 17, 2112
BASE = 1 << RADIX_BITS
D_EXPECTED = 449821627807829572516
PAIR_IDS = ((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))
SHIFTS = (4,3,2,2,1,0)
FOLD_ONE = ((0,1,1),(1,0,1),(2,3,-1),(3,2,-1))
Z0 = (0,0,0,0)
OMEGA = (0,-9,0,1)


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(root, name, digest):
    p = root / name
    need(p.is_file() and not p.is_symlink() and p.stat().st_size <= CAPS["file_bytes"],
         "bad immutable input " + name)
    b = p.read_bytes()
    need(len(b) <= CAPS["file_bytes"] and sha(b) == digest, "bad source pin " + name)
    return b


def check(x, packed=False):
    key = "packed_bits" if packed else "scalar_bits"
    n = abs(x).bit_length()
    need(n <= CAPS[key], key + " exceeded")
    OBS[key] = max(OBS[key], n)
    return x


def mul(x, y, packed=False):
    key = "packed_products" if packed else "scalar_products"
    OBS[key] += 1
    need(OBS[key] <= CAPS[key], key + " exceeded")
    return check(x*y, packed)


def total(items, packed=False):
    v = 0
    for x in items:
        v = check(v+x, packed)
    return v


def div_exact(x, y):
    OBS["exact_divisions"] += 1
    need(y > 0 and OBS["exact_divisions"] <= CAPS["exact_divisions"], "division guard")
    q, r = divmod(x, y)
    need(r == 0, "non-exact source denominator")
    return check(q)


def powers(x, n):
    out = [1]
    for _ in range(n):
        out.append(mul(out[-1], x))
    return out


def children(text, count):
    need(text.startswith("![") and text.endswith("]"), "missing outer vector")
    s, pos, out = text[2:-1], 0, []
    for i in range(count):
        start, depth = pos, 0
        need(s.startswith("![", pos), "missing branch vector")
        pos += 1
        while pos < len(s):
            c = s[pos]
            depth += (c == "[") - (c == "]")
            pos += 1
            if depth == 0:
                break
        need(depth == 0 and s[pos-1] == "]", "unterminated branch")
        out.append(s[start:pos])
        if i != count-1:
            need(pos < len(s) and s[pos] == ",", "wrong separator")
            pos += 1
    need(pos == len(s), "extra branch")
    return out


def helper_extract(helper, path):
    tree = ast.parse(helper, filename=path)
    defs = [x for x in tree.body if isinstance(x, ast.FunctionDef) and x.name in ("before","rows_of")]
    need([x.name for x in defs] == ["before","rows_of"], "pinned lexical helpers drift")
    scope = {"need": need, "re": re}
    exec(compile(ast.Module(body=defs,type_ignores=[]), path, "exec"), scope)
    keys = ("PAIR_ROWS", "POWER_SPEC")
    const = {x.targets[0].id: ast.literal_eval(x.value)
             for x in tree.body if isinstance(x, ast.Assign) and len(x.targets) == 1
             and isinstance(x.targets[0], ast.Name) and x.targets[0].id in keys}
    need(set(const) == set(keys), "pinned helper metadata drift")
    return scope["before"], scope["rows_of"], const


def pairs(row):
    pattern = r"\((-?0x[0-9a-f]{1,98}|0),(0x[0-9a-f]{1,28}|1)\)"
    ts = re.findall(pattern, row)
    need(len(ts) == 4 and row == ",".join(f"({x},{y})" for x,y in ts), "wrong original pair tokens")
    return [(check(int(x,16)),check(int(y,16))) for x,y in ts]


def read_tapes(src, before, rows, helper, p13, d):
    def source(s):
        return src[PREFIX+NS+s+".lean"]
    need(re.findall(r"^def quadraticW0Den : ℕ := (.+)$", source("W0TapeInput"), re.M) ==
         ["4*13^18"] and d == D_EXPECTED and d.bit_length() <= 69, "W0 input denominator")
    jet = rows(before(source("JetLiteral"),
                      "def quadraticJetLimbData : Fin 18 → Fin 4 → ℤ × ℕ :=",
                      "\nvariable {R :"), "!", 18)
    first = [(mul(6,p13[18]),mul(11,p13[18]),0,-p13[18])]
    for row in jet[:N-1]:
        first.append(tuple(mul(num,div_exact(d,den)) for num,den in pairs(row)))
    paid = [first]
    for name, digits, pinned in helper["POWER_SPEC"]:
        key = PREFIX+NS+"W0"+name+".lean"
        need(PINS[key] == pinned, "wrong paid power ingress")
        xt = rows(before(src[key],
                         f"def quadraticW0{name}Remainder : QuadraticTimeTapes :=",
                         f"def quadraticW0{name}Carry : QuadraticTimeTapes :="), "", 4)
        limbs = []
        for x in xt:
            tokens = x.split(",")
            need(len(tokens) == 33 and all(re.fullmatch(rf"-?0x[0-9a-f]{{1,{digits}}}",q)
                                           for q in tokens[:N]), "malformed paid prefix")
            limbs.append(tuple(check(int(q,16)) for q in tokens[:N]))
        paid.append(list(zip(*limbs)))
    need(len(paid) == 6 and all(len(p) == N and all(abs(x).bit_length() <= 1024
         for row in p for x in row) for p in paid), "paid prefix width/bit cap")
    need(before(source("W0PaidBank"), "def quadraticW0PaidRemainders : Fin 6→QuadraticTimeTapes :=",
                "noncomputable def quadraticW0PaidPowerBank") ==
         "![quadraticW0Tape,quadraticW0SquareRemainder,quadraticW0CubeRemainder,"
         "quadraticW0Power4Remainder,quadraticW0Power5Remainder,quadraticW0Power6Remainder]",
         "paid power order drift")
    source_q = before(source("StrippedCentreData"),
                      "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :=",
                      "\nend RKResearch")
    q = children(source_q,3)
    qr = [rows(q[k],"!",30) for k in (0,2)]
    need(pairs(qr[1][0]) == [(0,1)]*4, "unpaid q2 leading slot")
    palette0 = source("W0R0DenominatorPalette")
    palette2 = source("W0R2TargetPalette")
    den = before(palette0,"def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex")
    need(den.startswith("![") and den.endswith("]"), "bad denominator palette")
    t = den[2:-1].split(",")
    need(len(t) == 30 and all(re.fullmatch(r"0x[0-9a-f]{1,28}",x) for x in t)
         and [int(s,16) for s in t] == p13[1:], "denominator palette changed")
    ix = [rows(before(palette0,"def quadraticW0R0DenIndex : Fin 30→Fin 4→Fin 30 :=",
                      "def quadraticW0R0DenExponent"), "!",30),
          rows(before(palette2,"def quadraticW0R2DenIndex : Fin 29→Fin 4→Fin 29 :=",
                      "def quadraticW0R2DenExponent"), "!",29)]
    result = []
    for arm, off, L in ((0,0,30),(1,1,29)):
        tape = []
        for j in range(N):
            tok = ix[arm][j].split(",")
            need(len(tok) == 4 and all(re.fullmatch(r"[0-9]{1,2}",s) for s in tok), "bad scale index")
            e = [int(s)+1 for s in tok]
            raw = pairs(qr[arm][j+off])
            need(all(1 <= b <= L and de == p13[b] for (_,de),b in zip(raw,e)), "selected denominator mismatch")
            tape.append(tuple(mul(a,p13[L-b]) for (a,_),b in zip(raw,e)))
        need(all(abs(x).bit_length() <= 512 for row in tape for x in row), "q prefix bit cap")
        result.append(tape)
    return paid, result[0], result[1]


def mass_routes():
    fact, m = 1, [40320]
    for i in range(1,9):
        fact = mul(fact,i)
        m.append(div_exact(40320,fact))
    bottom = [0]*9
    bottom[8] = 1
    for i in range(7,-1,-1):
        bottom[i] = mul(i+1,bottom[i+1])
    need(bottom == m, "stock factorial/telescope mismatch")
    return m,bottom


def pplus(a,b):
    need(len(a) == len(b), "tape add shape")
    return [tuple(check(x+y) for x,y in zip(s,t)) for s,t in zip(a,b)]


def pminus(a,b):
    need(len(a) == len(b), "tape subtract shape")
    return [tuple(check(x-y) for x,y in zip(s,t)) for s,t in zip(a,b)]


def ps(k,a):
    return [tuple(mul(k,x) for x in s) for s in a]


def sh(a,k):
    need(0 <= k <= len(a), "invalid exact time shift")
    return [Z0]*k+a[:len(a)-k]


def lin(terms, bank, n):
    r = [Z0]*n
    for k,b in zip(terms,bank):
        if k:
            r = pplus(r,ps(k,b))
    return r


def head_weights(m):
    # The representation of the actual front coefficients is in Z[omega], omega^2=8.
    def ap(a,b):
        return tuple(check(x-y) for x,y in zip(a,b))
    A, B, C = (8,3), (-2,-2), (-4,2)
    H = ((-8,-3),ap(A,B),ap(B,C),C)
    Edown = H[:3]

    def push(out,k,coeff,factor):
        for i in (0,1):
            out[k][i] = check(out[k][i]+mul(coeff[i],factor))

    mats, defs = [], []
    for j in range(4):
        M, E = [[0,0] for _ in range(5)], [[0,0] for _ in range(4)]
        for i in range(4):
            g = 3-i
            push(M,g,H[i],m[i+j+2])
            push(M,g+1,H[i],-m[i+j+1])
            push(E,g,H[i],mul(4,m[i+j+1]))
            if i < 3:
                push(E,g-1,Edown[i],mul(i-3,m[i+j+2]))
        mats.append(M)
        defs.append(E)

    def affine_conv(a,b):
        c = [[0,0] for _ in range(8)]
        for i,(x,y) in enumerate(a):
            for j,(u,v) in enumerate(b):
                c[i+j][0] = check(c[i+j][0]+mul(x,u)+mul(8,mul(y,v)))
                c[i+j][1] = check(c[i+j][1]+mul(x,v)+mul(y,u))
        return c

    out = [pminus(affine_conv(mats[i],defs[j]),affine_conv(mats[j],defs[i])) for i,j in PAIR_IDS]
    need(all(len(w) == 8 and all(abs(x).bit_length() <= 70 for c in w for x in c)
             for w in out), "front sparse weight cap")
    return out


def omega(c):
    a,b,d,e = c
    return (check(-b-e),check(-mul(9,a)-d),check(b+mul(9,e)),check(a+d))


def weighted_dot(weights, arms):
    out = [[0]*4 for _ in range(N)]
    for w,v in zip(weights,arms):
        for j,y in enumerate(v):
            oy = omega(y)
            for i,(a,b) in enumerate(w[:N-j]):
                for k in range(4):
                    out[i+j][k] = check(out[i+j][k]+mul(a,y[k])+mul(b,oy[k]))
    return list(map(tuple,out))


def factored(paid, d, m, pair_rows):
    P = [(d[6],0,0,0)]+[Z0]*(N-1)
    graded = [P]+[ps(d[5-k],p) for k,p in enumerate(paid)]
    S = [lin(row,graded,N) for row in pair_rows]
    trust = [ps(-1,S[0]),ps(-1,S[1]),ps(-1,S[2]),pminus(S[2],S[3]),ps(-1,S[4]),ps(-1,S[5])]
    clock = [ps(-1,S[0]),ps(-2,S[1]),ps(-3,S[2]),pminus(pplus(S[1],S[2]),ps(2,S[3])),
             pminus(ps(2,S[2]),ps(3,S[4])),pminus(S[4],ps(3,S[5]))]
    weights = head_weights(m)
    left = weighted_dot(weights,[sh(p,n) for p,n in zip(clock,SHIFTS)])
    right = weighted_dot(weights,[sh(p,n) for p,n in zip(trust,SHIFTS)])
    need(all(len(p)==N and all(abs(x).bit_length()<=1560 for row in p for x in row)
             for p in (left,right)), "short dot fixture bound")
    return weights,left,right


def primary_one(a,b):
    out = [0]*RAW
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            for k,l,s in FOLD_ONE:
                a = mul(x[k],y[l])
                out[i+j] = check(out[i+j]+(a if s==1 else -a))
    return out


def quad(a,b,n,only_one=False):
    # Separately fold raw z^r from r=6 down. In the terminal calls the
    # other three reduced coordinates are not emitted or accumulated.
    if only_one:
        def limb_of_monomial(r):
            pol = [0]*7
            pol[r] = 1
            for k in (6,5,4):
                pol[k-2] = check(pol[k-2]+mul(10,pol[k]))
                pol[k-4] = check(pol[k-4]-pol[k])
            return pol[1]
        tab = tuple(limb_of_monomial(r) for r in range(7))
        out = [0]*n
        for i,x in enumerate(a[:n]):
            for j,y in enumerate(b[:n-i]):
                for k in range(4):
                    for l in range(4):
                        w = tab[k+l]
                        if w:
                            need(w in (-1,1), "bad one-limb fold weight")
                            term = mul(x[k],y[l])
                            out[i+j] = check(out[i+j]+(term if w==1 else -term))
        return out
    out = [[0]*7 for _ in range(n)]
    for i,x in enumerate(a[:n]):
        for j,y in enumerate(b[:n-i]):
            for k in range(4):
                for l in range(4):
                    out[i+j][k+l] = check(out[i+j][k+l]+mul(x[k],y[l]))
    reduced = []
    for row in out:
        for k in (6,5,4):
            row[k-2] = check(row[k-2]+mul(10,row[k]))
            row[k-4] = check(row[k-4]-row[k])
        reduced.append(tuple(row[:4]))
    return reduced


def raw_route(paid,q0,q2,d,mass):
    def pad(a):
        need(len(a) == N, "independent zero padding ingress")
        return a+[Z0]*(IND-N)

    P1,P2,P3 = [pad(t) for t in paid[:3]]
    one = [(d[3],0,0,0)]+[Z0]*(IND-1)
    bank = [one,ps(d[2],P1),ps(d[1],P2),P3]
    terminal_coeff = (sh(lin((0,0,-2,2),bank,IND),2),
                      sh(lin((0,-4,10,-4),bank,IND),1),
                      lin((-4,10,-8,2),bank,IND))
    f = [lin(mass[j+1:j+4],terminal_coeff,IND) for j in range(6)]

    def mul_omega_constant(c,k,x):
        # The independent path uses ordinary quartic reduction, not
        # the first path's special omega multiplication stencil.
        return quad([tuple(check((c if i==0 else 0)+mul(k,o)) for i,o in enumerate(OMEGA))],x,IND)

    @lru_cache(maxsize=160)
    def flow(w,j):
        if not w:
            need(0 <= j < 6, "raw literal head index")
            return f[j]
        S,T = flow(w[1:],j),flow(w[1:],j+1)
        if w[0] == "h":
            return pminus(T,sh(S,1))
        if w[0] == "m":
            return ps(j+1,T)
        need(w[0]=="f", "unsupported stock word letter")
        # Doubled front mark: z=2, x=t*(4+omega).
        return pminus(ps(mul(2,j+1),T),sh(mul_omega_constant(4,1,S),1))

    def cell(letter,i):
        w = ("h",letter)+(("h",),("m",),())[i]
        # 2*(balancedArchiveFlow): first mark doubled, second
        # prefactor 16+8*omega by (1+2*u-u^2)=0.
        return pminus(mul_omega_constant(2,3,flow(("h","f")+w,0)),
                      mul_omega_constant(16,8,flow(("h","h")+w,0)))

    def table(letter):
        h,c,r=(cell(letter,i) for i in range(3))
        side = pminus(quad(pad(q0),pminus(r,c),IND),
                      quad(sh(ps(13,pad(q2)),1),r,IND))
        return h,side

    t0,t1 = table("h")
    c0,c1 = table("m")
    a = quad(t0,c1,IND,only_one=True)
    b = quad(t1,c0,IND,only_one=True)
    return [check(x-y) for x,y in zip(a,b)]


def pack(p):
    r = 0
    for x in reversed(p):
        r = check(mul(r,BASE,True)+x,True)
    return r


def zmajor(t):
    return list(map(list,zip(*t)))


def pack_check(q0,q2,left,right,lo,hi):
    C = [zmajor(t) for t in (q0,left,q2,right)]
    p0,n,p2,w = [[pack(x) for x in a] for a in C]

    def value(a,b):
        def term(i,j,s):
            q = mul(a[i],b[j],True)
            return q if s==1 else -q
        return total((term(i,j,s) for i,j,s in FOLD_ONE),True)

    def bound(a,b):
        return total(mul(sum(map(abs,a[i])),sum(map(abs,b[j]))) for i,j,_ in FOLD_ONE)

    lhs = check(value(p0,n)-mul(13,value(p2,w),True),True)
    rhs = check(pack(lo)+mul(1 << (RADIX_BITS*N),pack(hi),True),True)
    norm = check(bound(C[0],C[1])+mul(13,bound(C[2],C[3]))+
                 sum(map(abs,lo))+sum(map(abs,hi)))
    need(lhs == rhs and norm < BASE and OBS["packed_products"] == CAPS["packed_products"],
         "signed radix/carry or exact pack ledger mismatch")
    return norm.bit_length()


def fmt(t):
    return "["+",".join(hex(x) for x in t)+"]"


def tape(p):
    return "!["+",\n  ".join(fmt(a) for a in zmajor(p))+"]"


def data(weights,left,right,rem,high):
    rows = ["!["+fmt([p[0] for p in w])+","+fmt([p[1] for p in w])+"]" for w in weights]
    weight_text = "!["+",\n  ".join(rows)+"]"
    return f"""module

public import RKCert.ReviewedNative.{NS}W0I3MiddleLeftLimbOne

@[expose] public section

/-! Fixtures for one W=0 middle x core limb. The two dot tapes
and the packed witness are data, not checked physical reads. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0I3MiddleLeftWeights : Fin 6→Fin 2→ZP :=
  {weight_text}

def quadraticW0I3MiddleLeftClockTape : QuadraticTimeTapes :=
  {tape(left)}

def quadraticW0I3MiddleLeftWedgeTape : QuadraticTimeTapes :=
  {tape(right)}

def quadraticW0I3MiddleLeftOneBase : ℕ := {hex(BASE)}
def quadraticW0I3MiddleLeftOneRemainder : ZP := {fmt(rem)}
def quadraticW0I3MiddleLeftOneHigh : ZP := {fmt(high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
"""


def run():
    p = argparse.ArgumentParser(allow_abbrev=False)
    for flag in ("selector","repo","out"):
        p.add_argument("--"+flag, action="append", required=True)
    x = p.parse_args()
    need(x.selector == [SEL] and len(x.repo) == len(x.out) == 1, "one fixed invocation only")
    root, out = Path(x.repo[0]), Path(x.out[0])
    need(root.is_absolute() and root.is_dir(), "canonical absolute source root required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out) and not out.is_relative_to(root), "absent isolated output")
    need(len(PINS) == 32, "wrong exact pin count")
    raw = {name: pin(root,name,h) for name,h in PINS.items()}
    nbytes = sum(map(len,raw.values()))
    need(nbytes <= CAPS["input_bytes"], "pinned input byte cap")
    prior = json.loads(raw[HELPER_RECEIPT])
    need(prior["generator_sha256"] == PINS[HELPER] and prior["selector"] == "W0 doubled signed c2.b only",
         "wrong immutable lexical helper receipt")
    before,rows,aux = helper_extract(raw[HELPER],HELPER)
    src = {p:b.decode("utf-8") for p,b in raw.items() if p.endswith(".lean")}
    def compact(s):
        return "".join(s.split())
    S = lambda name: compact(src[PREFIX+NS+name+".lean"])
    need("quadraticTapePrefix15quadraticW0R0SmallTape" in S("W0I3MiddleLeftIngress") and
         "quadraticTapePrefix15quadraticW0R2SmallTape" in S("W0I3MiddleLeftIngress") and
         ".coeff13(quadraticTapeProductExprquadraticW0I3LeftQ2TapeWj)" in S("W0I3MiddleLeftLimbOne") and
         "(shift[1]15)" in S("W0I3MiddleLeftLimbOne"), "wrong fixed limb expression")
    p13 = powers(13,30)
    d = mul(4,p13[18])
    dp = powers(d,6)
    paid,q0,q2 = read_tapes(src,before,rows,aux,p13,d)
    m,independent_mass = mass_routes()
    need(len(aux["PAIR_ROWS"]) == 6 and all(len(r) == 7 for r in aux["PAIR_ROWS"]), "paid pair rows shape")
    weights,left,right = factored(paid,dp,m,aux["PAIR_ROWS"])
    a,b = primary_one(q0,left),primary_one(q2,right)
    exact = [check(x-mul(13,y)) for x,y in zip(a,b)]
    rem,high = exact[:N],exact[N:]
    ind = raw_route(paid,q0,q2,dp,independent_mass)
    need(len(ind)==IND and ind[:2]==[0,0] and ind[2:]==[mul(4,g) for g in rem],
         "independent double-cell p3.x raw shift mismatch")
    need(len(rem)==15 and len(high)==14 and OBS["exact_divisions"]==64, "output/division ledger drift")
    normbits = pack_check(q0,q2,left,right,rem,high)
    source = data(weights,left,right,rem,high).encode("utf-8")
    order = (sha(source)+"  "+PREFIX+MODULE+".lean\n").encode("ascii")
    receipt = {
        "status": "PASS", "selector": SEL, "generator_sha256": sha(Path(__file__).read_bytes()),
        "input_pins": PINS, "pinned_input_bytes": nbytes, "caps": CAPS, "observed": OBS,
        "retained": N, "high": len(high), "radical_limb": 1, "radix_bits": RADIX_BITS,
        "packed_norm_bits": normbits, "raw_structural_zero_slots": 2,
        "independent_raw_scaled_head_matches": 15, "scale": "13^30*D^6",
        "data_sha256": sha(source), "order_sha256": sha(order),
        "scope": "data only; two dot fits and one kernel carry remain separate; no incidence conclusion",
    }
    rb = (json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(len(source)+len(order)+len(rb) <= CAPS["output_bytes"], "sealed output byte cap")
    out.mkdir()
    (out/(MODULE+".lean")).write_bytes(source)
    (out/"ORDER.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(rb)
    print(f"PASS {SEL} scalar/packed/div {OBS['scalar_products']}/{OBS['packed_products']}/{OBS['exact_divisions']}"
          f" bits {OBS['scalar_bits']}/{OBS['packed_bits']} source {sha(source)} receipt {sha(rb)}")


if __name__ == "__main__":
    run()
