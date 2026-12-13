#!/usr/bin/env python3
"""One W=0 short slot-3 z fixture, radical limb one only.

Reuse the immutable six paid power prefixes and existing N/W code. The
independent route reads the literal strict and empty-word reflected cells.
No p3.x execution, other output radical limb, or Lean invocation.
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
MODULE = NS + "W0I3MiddleLeftMassOneData"
SELECTOR = "w0-i3-middle-left-z-one"
OLD = "ai-generated/research/sdirk8-w0-i3-middle-left-one/"
LEX = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/"
X = OLD + "exact-w0-i3-middle-left-one.py"
PARSER = LEX + "exact-w0-c2b.py"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/GradedIntegralWord.lean": "43bb9d8aa1acd82ac84b689f9fe6d0731f27d77d26f546563d0b944f9da24b9e",
    "ai-generated/lean/RKCert/ReviewedNative/GradedTwoClockCofactors.lean": "0ea6255eafdc101cc822e339ba8ebbef91b8cbc2c5b3eb7dd906ece2796b42e3",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPackedExprEquality.lean": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyPacking.lean": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveCells.lean": "05cba956ce1ff46dd4d317ccb93c128cc783514d4eec19edd11e5f5944abdca7",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveCofactorScaling.lean": "01cffce57221904059587e1bcecfaca1e0fe8a8a9bae0e3ec352dbead25c9d11",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveHead.lean": "64add2b595def1b24cb66c1f7bb0ed2aa08aa4278e0034eee668c25061aed4a3",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveMiddle.lean": "6f6110fe09cd715c1f2e34de14ded169c4796e4beb46b37d3340b6e524558d7c",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftDotCircuit.lean": "582eba7a5d36f68ce3abddce8e31adfd8aa61734948c26933c93f1d617466c1d",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftMass.lean": "142341671d011caa82326fc8a9137d93b3174a7230f6d7c9c22c63303e0168f4",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftWeights.lean": "e9491253eae6ac7f59f02054d6906b65cbc3369a936f2a2aadcb167f32b02f6e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral.lean": "90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticSharedExteriorPowers.lean": "5d870a8f3b73908c57993503d1e7a93b72bc5f8a852517329ec2a8d86ffc914f",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData.lean": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit.lean": "617de66bb20c7c8847e9fd3773acf448f33634bdf0d73ffe487cc9d7ace57d32",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictWeightsRead.lean": "52e8b391499403093bc917253472b0cb8d433224c5bed1adef691cdc922a1f93",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Cube.lean": "57a0aba3039ac37bb498cd180dc682f83534075b00ca0e8eeb7d27fff18c812b",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassDotRead.lean": "5914538f2c5a8546a1c31fc3dcebfc5e0fb999c29e66c2dbb2a2d76a03a13ed0",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassIngress.lean": "ed9842d830ac659816523701304358f63c19fa35c558626ae6075f96874bf38a",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassLimbOne.lean": "320e4bae77a4a5289c99a5406adb156d71961fcdf7b3a273caf4667b5677743f",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassWeights.lean": "e2055fdeab8ad0281fef8ea0f8edcbc0ca237fb52b66db754519da93b284864a",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank.lean": "56ea9243a3a9735f791fa67da6b50f77cc105e4bc7ba4684d360d9265b5e243e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power4.lean": "68927236590d83503b5d31523800c210d6bda96444da7472423fe2a09bbdc8cd",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power5.lean": "3e7641675adb43e7c0de73929c2e21f269cc24d181bc9fcb985a41e5050ffaa2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power6.lean": "35fe21de17849896179610a7c3d00ced1b311b7c0f205cde74c3a30fd1640f22",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CommonTargetRead.lean": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DenominatorPalette.lean": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetPalette.lean": "1a913d8358093718a44ded270fe4529e5d7b7619abf09c389b13e689a8895b97",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetRead.lean": "0723bad73b8f195980fc6cdb0a3d75c7822f8a7111c4f62bebf34db214c06312",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Square.lean": "b983537fc9cda416483885c30d87dd770fafc60e93f49af7fa4746c978f98f93",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput.lean": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveQ0Factor.lean": "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8RegularBilinearRows.lean": "18ce2a2d51cdcfc5399fc038c41ba8ee302307384b1b904807c83bdedf8faeda",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py": "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json": "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4",
    "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py": "66e5a73310e5e82a13ef741f00757801dde1a07299f6f4caf6b7d2f66dd26816",
    "ai-generated/research/sdirk8-w0-i3-middle-left-one/receipt.json": "d26f2028954cedb9889f25b074aca01a1c6a47dd5102c30b269820342c0f7e74"
}
CAPS = {
    "file_bytes": 131072, "input_bytes": 524288, "output_bytes": 65536,
    "scalar_products": 40000, "scalar_bits": 1728, "exact_divisions": 68,
    "packed_products": 297, "packed_bits": 43008,
}
OBS = {"scalar_products": 0, "scalar_bits": 0, "exact_divisions": 0,
       "packed_products": 0, "packed_bits": 0}
N, RAW, IND, RADIX_BITS = 16, 31, 17, 1344
BASE = 1 << RADIX_BITS
D_EXPECTED = 449821627807829572516
PAIRS = ((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))
SHIFTS = (4,3,2,2,1,0)
FOLD_ONE = ((0,1,1),(1,0,1),(2,3,-1),(3,2,-1))
Z0 = (0,0,0,0)
OMEGA = (0,-9,0,1)
HEAD = ((-8,-3),(10,5),(2,-4),(-4,2))
LENGTHS = (3,4,5,5,6,7)
PRIMARY_PRODUCTS = 16690


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def pin(root, name, digest):
    p = root / name
    need(p.is_file() and not p.is_symlink() and p.stat().st_size <= CAPS["file_bytes"],
         "wrong immutable file " + name)
    b = p.read_bytes()
    need(len(b) <= CAPS["file_bytes"] and sha(b) == digest, "wrong source pin " + name)
    return b


def helpers(raw):
    # No old main, fixture values, or top-level arithmetic is imported.
    scope = {k: globals()[k] for k in (
        "NS","PREFIX","PINS","CAPS","OBS","N","RAW","RADIX_BITS","BASE",
        "FOLD_ONE","D_EXPECTED","Z0","need","re")}
    lex = ast.parse(raw[PARSER], filename=PARSER)
    old = ast.parse(raw[X], filename=X)
    names = ("before","rows_of")
    defs = [x for x in lex.body if isinstance(x,ast.FunctionDef) and x.name in names]
    need(tuple(x.name for x in defs) == names, "lexical helper schema drift")
    exec(compile(ast.Module(body=defs,type_ignores=[]),PARSER,"exec"),scope)
    spec = [ast.literal_eval(x.value) for x in lex.body if isinstance(x,ast.Assign)
            and len(x.targets)==1 and isinstance(x.targets[0],ast.Name)
            and x.targets[0].id=="POWER_SPEC"]
    need(len(spec)==1 and tuple(x[0] for x in spec[0]) == ("Square","Cube","Power4","Power5","Power6"),
         "paid power loader schema")
    names = ("check","mul","total","div_exact","powers","children","pairs","read_tapes","mass_routes",
             "pplus","pminus","ps","sh","lin","omega","weighted_dot","primary_one","quad",
             "pack","zmajor","pack_check","fmt","tape")
    defs = [x for x in old.body if isinstance(x,ast.FunctionDef) and x.name in names]
    need(tuple(x.name for x in defs) == names, "unchanged bounded helper schema")
    exec(compile(ast.Module(body=defs,type_ignores=[]),X,"exec"),scope)
    return scope, {"POWER_SPEC":spec[0]}


def stock_codes(source, before, rows):
    w = before(source("W0C2StrictCircuit"),"def quadraticC2WCode : Fin 6→List (ℤ×Fin 7) :=",
               "def quadraticC2Linear {R : Type*}")
    n = before(source("I3MiddleLeftDotCircuit"),"def quadraticI3LeftNCode : Fin 6→List (ℤ×Fin 7) :=",
               "def quadraticI3LeftDotExpr")
    prefix = "![quadraticC2WCode0,"
    need(n.startswith(prefix), "left N first stencil source")
    w = rows(w,"",6)
    n = [w[0]] + rows("![" + n[len(prefix):],"",5)

    def parse(v):
        result = []
        for r,k in zip(v,LENGTHS):
            ts = re.findall(r"\((-?[0-9]{1,3}),([0-6])\)",r)
            need(len(ts)==k and r==",".join(f"({c},{j})" for c,j in ts),
                 "closed stock stencil tokens")
            row = tuple((int(c),int(j)) for c,j in ts)
            need(tuple(j for _,j in row)==tuple(range(6,6-k,-1))
                 and all(0<abs(c)<=676 for c,_ in row), "closed stock stencil range")
            result.append(row)
        return result
    pairsrc = source("W0C2StrictWeightsRead")
    need(before(pairsrc,"def quadraticC2Pair : Fin 6→Fin 4×Fin 4 :=","def quadraticC2Shift") ==
         "![" + ",".join(f"({i},{j})" for i,j in PAIRS) + "]", "stock pair order")
    need(before(pairsrc,"def quadraticC2Shift : Fin 6→ℕ :=","def quadraticC2Sum") ==
         "![" + ",".join(map(str,SHIFTS)) + "]", "stock shift order")
    return parse(n),parse(w)


def guard_shape(source, before, code):
    def compact(name):
        return "".join(source(name).split())

    weights = compact("W0I3MiddleLeftMassWeights")
    heads = compact("I3MiddleLeftWeights")
    ingress = compact("W0I3MiddleLeftMassIngress")
    limb = compact("W0I3MiddleLeftMassLimbOne")
    dot = compact("W0I3MiddleLeftMassDotRead")
    need("quadraticI3OmegaHopCoeffs:Fin4→ℤ×ℤ:=![" +
         ",".join(f"({x},{y})" for x,y in HEAD) + "]" in heads,
         "changed affine front heads")
    need("(quadraticI3OmegaFrontMomentTapek2)(quadraticI3OmegaFrontMomentTapel1)" in weights
         and "(quadraticI3OmegaFrontMomentTapel2)(quadraticI3OmegaFrontMomentTapek1)" in weights,
         "wrong strict–mass wedge")
    need("quadraticTapePrefix16(quadraticW0PaidRemaindersi)" in ingress
         and "quadraticTapePrefix16quadraticW0R0SmallTape" in ingress
         and "quadraticTapePrefix16quadraticW0R2SmallTape" in ingress
         and ".coeff13(quadraticTapeProductExprquadraticW0I3LeftMassQ2TapeWj)" in limb
         and "(shift[1]16)" in limb
         and "quadraticI3LeftDotWindowFit16quadraticI3LeftNCode" in dot,
         "wrong arithmetic window or cofactor scale")
    tc = before(source("TimeCarry"),"def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
                "def quadraticTapeCarryCheck")
    need(tc=="letc:=quadraticRawTapeProductpq![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),"
         ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]",
         "stock quartic reduction")
    need(len(code)==2 and all(len(x)==6 for x in code), "stock N/W code count")


def mass_front(h,m):
    check, mul, sub = (h[k] for k in ("check","mul","pminus"))
    # Coefficient degree 3-i contains the i-th literal affine head.
    mom = {s: [[tuple(mul(c,m[3-k+j+s]) for c in HEAD[3-k])
                for k in range(4)] for j in range(4)] for s in (1,2)}

    def times(a,b):
        out = [[0,0] for _ in range(7)]
        for i,(x,y) in enumerate(a):
            for j,(u,v) in enumerate(b):
                out[i+j][0]=check(out[i+j][0]+mul(x,u)+mul(8,mul(y,v)))
                out[i+j][1]=check(out[i+j][1]+mul(x,v)+mul(y,u))
        return out

    w = [sub(times(mom[2][i],mom[1][j]),times(mom[2][j],mom[1][i])) for i,j in PAIRS]
    need(all(len(p)==7 and all(abs(x).bit_length()<=45 for z in p for x in z) for p in w),
         "seven-slot affine weight bound")
    return w


def short_dots(h,paid,dp,code,w):
    ps,lin,sh,wd = (h[k] for k in ("ps","lin","sh","weighted_dot"))
    one = [(dp[6],0,0,0)]+[Z0]*(N-1)
    grade = [one]+[ps(dp[5-k],p) for k,p in enumerate(paid)]
    need(all(abs(x).bit_length()<=696 for p in grade for c in p for x in c),
         "paid homogeneous power coefficient bound")

    def arm(rows):
        r = wd(w,[sh(lin(tuple(c for c,_ in row),[grade[k] for _,k in row],N),s)
                  for row,s in zip(rows,SHIFTS)])
        need(len(r)==N and all(abs(x).bit_length()<=768 for c in r for x in c), "dot tape cap")
        return r
    return arm(code[0]),arm(code[1])


def raw_selected(h,paid,q0,q2,dp,mass):
    # In the raw read, use strict [none] versus the empty mass word.
    # Pad unpaid degree 16 by zero only for this independent comparison.
    check,mul,lin,ps,sh,sub,quad = (h[k] for k in ("check","mul","lin","ps","sh","pminus","quad"))

    def pad(p):
        need(len(p)==N, "independent terminal prefix width")
        return p+[Z0]
    p1,p2,p3 = [pad(p) for p in paid[:3]]
    bank = [[(dp[3],0,0,0)]+[Z0]*(IND-1),ps(dp[2],p1),ps(dp[1],p2),p3]
    head = (sh(lin((0,0,-2,2),bank,IND),2),
            sh(lin((0,-4,10,-4),bank,IND),1),
            lin((-4,10,-8,2),bank,IND))
    f = [lin(mass[j+1:j+4],head,IND) for j in range(6)]

    def marked(c,k,p):
        a = tuple(check((c if i==0 else 0)+mul(k,w)) for i,w in enumerate(OMEGA))
        return quad([a],p,IND)

    @lru_cache(maxsize=160)
    def flow(word,j):
        need(0<=j and j+len(word)<=5, "independent literal word index")
        if not word:
            return f[j]
        p,q = flow(word[1:],j),flow(word[1:],j+1)
        if word[0]=="h":
            return sub(q,sh(p,1))
        if word[0]=="m":
            return ps(j+1,q)
        need(word[0]=="f", "unexpected independent stock letter")
        return sub(ps(mul(2,j+1),q),sh(marked(4,1,p),1))

    def cell(middle,i):
        w = ("h",)+middle+(("h",),("m",),())[i]
        return sub(marked(2,3,flow(("h","f")+w,0)),marked(16,8,flow(("h","h")+w,0)))

    q0raw,q2raw = pad(q0),sh(ps(13,pad(q2)),1)
    def table(middle):
        h0,c,r = [cell(middle,i) for i in range(3)]
        return h0,sub(quad(q0raw,sub(r,c),IND),quad(q2raw,r,IND))

    t00,t10 = table(("h",))
    m00,m10 = table(())
    a = quad(t00,m10,IND,only_one=True)
    b = quad(t10,m00,IND,only_one=True)
    return [check(x-y) for x,y in zip(a,b)]


def data(h,w,n,v,rem,high):
    fmt, tape = h["fmt"], h["tape"]
    ww = "![" + ",\n  ".join("!["+fmt([c[0] for c in z])+","+fmt([c[1] for c in z])+"]" for z in w) + "]"
    return f"""module

public import RKCert.ReviewedNative.{NS}W0I3MiddleLeftMassLimbOne

@[expose] public section

/-! Two shared 16-slot dot fixtures and one signed z¹ carry.
These literal candidates do not by themselves prove a physical read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0I3MiddleLeftMassFixtureWeights : Fin 6→Fin 2→ZP :=
  {ww}

def quadraticW0I3MiddleLeftMassClockTape : QuadraticTimeTapes :=
  {tape(n)}

def quadraticW0I3MiddleLeftMassWedgeTape : QuadraticTimeTapes :=
  {tape(v)}

def quadraticW0I3MiddleLeftMassOneBase : ℕ := {hex(BASE)}
def quadraticW0I3MiddleLeftMassOneRemainder : ZP := {fmt(rem)}
def quadraticW0I3MiddleLeftMassOneHigh : ZP := {fmt(high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
"""


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    for name in ("selector","repo","out"):
        ap.add_argument("--"+name,action="append",required=True)
    a = ap.parse_args()
    need(a.selector==[SELECTOR] and len(a.repo)==len(a.out)==1, "one fixed selector only")
    root,out = Path(a.repo[0]),Path(a.out[0])
    need(root.is_absolute() and root.is_dir() and root==root.resolve(), "canonical absolute root")
    need(out.is_absolute() and out.parent.is_dir() and out.parent==out.parent.resolve()
         and not out.is_relative_to(root) and not os.path.lexists(out), "absent isolated output")
    need(len(PINS)==39, "complete scoped ingress pin count")
    raw = {p:pin(root,p,d) for p,d in PINS.items()}
    nbytes = sum(map(len,raw.values()))
    need(nbytes<=CAPS["input_bytes"], "total pinned input byte cap")
    xprior = json.loads(raw[OLD+"receipt.json"])
    cprior = json.loads(raw[LEX+"receipt.json"])
    need(xprior["generator_sha256"]==PINS[X] and xprior["selector"]=="w0-i3-middle-left-x-one"
         and cprior["generator_sha256"]==PINS[PARSER] and cprior["selector"]=="W0 doubled signed c2.b only",
         "immutable helper receipts")
    h,powspec = helpers(raw)
    source = lambda k: raw[PREFIX+NS+k+".lean"].decode("utf-8")
    before,rows = h["before"],h["rows_of"]
    code = stock_codes(source,before,rows)
    guard_shape(source,before,code)
    mul,check,powers = (h[k] for k in ("mul","check","powers"))
    p13 = powers(13,30)
    d = mul(4,p13[18])
    dp = powers(d,6)
    src = {p:b.decode("utf-8") for p,b in raw.items() if p.endswith(".lean")}
    paid,q0,q2 = h["read_tapes"](src,before,rows,powspec,p13,d)
    need(all(abs(x).bit_length()<=289 for c in paid[0] for x in c), "P1 canonical prefix bit bound")
    m,ind_m = h["mass_routes"]()
    w = mass_front(h,m)
    n,v = short_dots(h,paid,dp,code,w)
    primary = h["primary_one"]
    exact = [check(x-mul(13,y)) for x,y in zip(primary(q0,n),primary(q2,v))]
    need(OBS["scalar_products"]==PRIMARY_PRODUCTS and len(exact)==RAW, "primary ledger or width")
    rem,high = exact[:N],exact[N:]
    ind = raw_selected(h,paid,q0,q2,dp,ind_m)
    need(len(rem)==16 and len(high)==15 and len(ind)==17 and
         ind[0]==0 and ind[1:]==[mul(4,g) for g in rem], "independent literal rowCross mismatch")
    need(OBS["exact_divisions"]==68, "fixed input/factorial quotient ledger")
    normbits = h["pack_check"](q0,q2,n,v,rem,high)
    source_bytes = data(h,w,n,v,rem,high).encode("utf-8")
    order = (sha(source_bytes)+"  "+PREFIX+MODULE+".lean\n").encode("ascii")
    receipt = {
        "status": "PASS", "selector": SELECTOR, "generator_sha256": sha(Path(__file__).read_bytes()),
        "input_pins": PINS, "pinned_input_bytes": nbytes, "caps": CAPS, "observed": OBS,
        "retained": N, "high": len(high), "radical_limb": 1, "radix_bits": RADIX_BITS,
        "packed_norm_bits": normbits, "primary_scalar_products": PRIMARY_PRODUCTS,
        "independent_word_pair": ["strict","empty mass"],
        "raw_structural_zero_slots": 1, "independent_raw_scaled_head_matches": N,
        "scale": "13^30*D^6", "data_sha256": sha(source_bytes), "order_sha256": sha(order),
        "scope": "data only; six weight fits, eight dot prefixes and one selected carry remain separate",
    }
    rb = (json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(len(source_bytes)+len(order)+len(rb)<=CAPS["output_bytes"], "sealed output byte cap")
    out.mkdir()
    (out/(MODULE+".lean")).write_bytes(source_bytes)
    (out/"ORDER.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(rb)
    print(f"PASS {SELECTOR} scalar/packed/div {OBS['scalar_products']}/{OBS['packed_products']}/{OBS['exact_divisions']}"
          f" bits {OBS['scalar_bits']}/{OBS['packed_bits']} data {sha(source_bytes)} receipt {sha(rb)}")


if __name__ == "__main__":
    main()
