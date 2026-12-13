#!/usr/bin/env python3
"""One true premix mixed(J) checkpoint: row 1, radical z^1, width 16."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re

PRE = "ai-generated/lean/RKCert/ReviewedNative/"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
C2 = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py"
LEFT = "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py"
SEL = "w0-right-defect-premix-mixj-one"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/GradedIntegralWord.lean": "43bb9d8aa1acd82ac84b689f9fe6d0731f27d77d26f546563d0b944f9da24b9e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectConcreteCircuit.lean": "dbe00d488125e8bce7ad6c15e29ce29461f957ceaec5896c0c6ef1e2f4db8bb9",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectExpr.lean": "80b60692838763be9a3102de2e074ffd8d903f30d527f50cade510e923c50933",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectRowCheckpoints.lean": "198d461cdca98f3bd34601c2e130e3f6dd4c53d12a4f5bab78f694c02af513f7",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral.lean": "90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData.lean": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit.lean": "617de66bb20c7c8847e9fd3773acf448f33634bdf0d73ffe487cc9d7ace57d32",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Cube.lean": "57a0aba3039ac37bb498cd180dc682f83534075b00ca0e8eeb7d27fff18c812b",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixExpr.lean": "31e04642b8e71018b9ead29ee7d3b8b5a656a961d031bb9a03893094089ed0dd",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank.lean": "56ea9243a3a9735f791fa67da6b50f77cc105e4bc7ba4684d360d9265b5e243e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CommonTargetRead.lean": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DenominatorPalette.lean": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetPalette.lean": "6cd6be32ff46be1d05b634ab1ee2cfb303b7ea21ee629a3c50f5d6cabf42dc17",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetRead.lean": "76ec1f73ba102c08d9b9cb1e188574387d3c3d1b8359732aa14c44e9d429d610",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Square.lean": "b983537fc9cda416483885c30d87dd770fafc60e93f49af7fa4746c978f98f93",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput.lean": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveQ0Factor.lean": "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py": "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9",
    "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py": "66e5a73310e5e82a13ef741f00757801dde1a07299f6f4caf6b7d2f66dd26816"
}
N = 16
Z = (0,0,0,0)
CLOCK = ((0,0,0),(8,3,2),(-4,-4,1),(-12,6,0))
HEAD = ((8,3,2),(-2,-2,1),(-4,2,0),(0,0,0))
CAPS = {"scalar_products":6859,"scalar_bits":1088,"exact_divisions":68,"packed_products":0,
        "input_file_bytes":131072,"input_bytes":262144,"output_bytes":12288}
OBS = {"scalar_products":0,"scalar_bits":0,"exact_divisions":0,"packed_products":0}
WINDOWS = {"powers":[16,16,16],"q0":16,"q1_div_x":15,"mix_output":16}


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def check(x):
    n=abs(x).bit_length()
    need(n<=CAPS["scalar_bits"],"signed register cap")
    OBS["scalar_bits"]=max(OBS["scalar_bits"],n)
    return x


def mul(a,b):
    OBS["scalar_products"]+=1
    need(OBS["scalar_products"]<=CAPS["scalar_products"],"product count")
    return check(a*b)


def div_exact(a,b):
    OBS["exact_divisions"]+=1
    need(b>0 and OBS["exact_divisions"]<=CAPS["exact_divisions"],"exact input division")
    q,r=divmod(a,b)
    need(r==0,"original denominator mismatch")
    return check(q)


def path(k):
    return PRE+NS+k+".lean"


def pin(root,name,expected):
    f=root/name
    need(f.is_file() and not f.is_symlink() and f.resolve()==f
         and f.stat().st_size<=CAPS["input_file_bytes"],"immutable source "+name)
    b=f.read_bytes()
    need(len(b)<=CAPS["input_file_bytes"] and sha(b)==expected,"source digest "+name)
    return b


def helpers(raw):
    h={"need":need,"mul":mul,"check":check,"div_exact":div_exact,"re":re}
    for name,defs in ((C2,("before","rows_of")),(LEFT,("children","pairs","mass_routes","quad"))):
        t=ast.parse(raw[name],filename=name)
        got=[f for f in t.body if isinstance(f,ast.FunctionDef) and f.name in defs]
        need(tuple(f.name for f in got)==defs,"immutable lexical and independent helpers")
        exec(compile(ast.Module(body=got,type_ignores=[]),name,"exec"),h)
    return h


def source_guards(s,mass,heads,before):
    compact=lambda a:"".join(a.split())
    guard=lambda k,a,b,e: need(before(s(k),a,b)==e,"original source form "+a)
    c="I3RightDefectConcreteCircuit"
    guard(c,"def i3DEFrozen (n : ℕ) (j : Fin 4) : QuadraticI3DefectExpr :=","section Read",
          "letA:=i3DEAmpsn0letB:=i3DEAmpsn1letC:=i3DEAmpsn2"
          "i3DAdd(i3DAdd(i3DShift2(i3DScale(-3*(mass(j.val+2):ℤ))A))"
          "(i3DShift1(i3DScale(2*(mass(1+j.val+2):ℤ))(i3DSubAB))))"
          "(i3DScale(mass(2+j.val+2):ℤ)(i3DSubBC))")
    guard(c,"def i3DEFixedWeight (s : Fin 3) (j : Fin 4) : ℤ×ℤ×ℕ :=","def i3DEFixed (s",
          "(![![(-8,-3,3),(10,5,2),(2,-4,1),(-4,2,0)],![(0,0,0),(8,3,2),(-4,-4,1),(-12,6,0)],"
          "![(8,3,2),(-2,-2,1),(-4,2,0),(0,0,0)]]:Fin3→Fin4→ℤ×ℤ×ℕ)sj")
    guard(c,"def i3DEQ0 (n : ℕ) : QuadraticI3DefectExpr :=","def i3DEAct (",
          "i3DAtom(quadraticTapePrefixnquadraticW0R0SmallTape)defi3DEQDiv(n:ℕ):QuadraticI3DefectExpr:="
          "i3DScale13(i3DAtom(quadraticTapePrefixnquadraticW0R1SmallTape))")
    guard(c,"def i3DEAmps (n : ℕ) : Fin 3→QuadraticI3DefectExpr :=","def i3DEVHop (",
          "letd:ℤ:=quadraticW0DenletP:=i3DScale(d^2)(i3DEPowern0)letQ:=i3DScaled(i3DEPowern1)"
          "letU:=i3DEPowern2![i3DScale2(i3DSubUQ),i3DAdd(i3DAdd(i3DScale(-4)U)(i3DScale10Q))"
          "(i3DScale(-4)P),i3DAdd(i3DAdd(i3DAdd(i3DScale2U)(i3DScale(-8)Q))(i3DScale10P))"
          "(i3DConst(-4*d^3))]")
    guard("W0I3RightDefectPremixExpr",
          "def i3DEPremixMix (p : Fin 4→QuadraticI3DefectExpr) : QuadraticI3DefectExpr :=",
          "def quadraticW0I3RightDefectXFExpr",
          "i3DSub(i3DMul(i3DEQ016)(i3DEPremixDot1p))(i3DMul(i3DShift1(i3DEQDiv16))(i3DEPremixDot2p))")
    guard("I3RightDefectExpr","def i3DMul (p q : QuadraticI3DefectExpr) : QuadraticI3DefectExpr :=",
          "variable {R :", "letc:=i3DRawMulpq"
          "![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),.plus(.plus(c2)(.coeff10(c4)))"
          "(.coeff99(c6)),.plus(c3)(.coeff10(c5))]")
    guard("I3RightDefectExpr","def i3DRawMul (p q : QuadraticI3DefectExpr) : Fin 7→Expr :=",
          "def i3DMul (","letc:=funij=>Expr.times(pi)(qj)![c00,.plus(c01)(c10),"
          ".plus(.plus(c02)(c11))(c20),.plus(.plus(.plus(c03)(c12))(c21))(c30),"
          ".plus(.plus(c13)(c22))(c31),.plus(c23)(c32),c33]")
    guard("W0C2StrictCircuit","def quadraticC2OmegaExpr (p : Fin 4→Expr) : Fin 4→Expr :=",
          "def quadraticC2ExprSum","![.minus(.coeff(-1)(p1))(p3),.minus(.coeff(-9)(p0))(p2),"
          ".plus(p1)(.coeff9(p3)),.plus(p0)(p2)]")
    need("![quadraticW0Tape,quadraticW0SquareRemainder,quadraticW0CubeRemainder," in compact(s("W0PaidBank"))
         and "i3DAtom(quadraticTapePrefixn(quadraticW0PaidRemainders⟨j.val,byomega⟩))" in compact(s(c)),
         "three leading paid power indices")
    need("![i3DEPremixDot0T,i3DEPremixMixJ,i3DEPremixDot0J,i3DEPremixMixT]" in
         compact(s("I3RightDefectRowCheckpoints"))
         and "letJ:=i3DEFrozen16" in compact(s("I3RightDefectRowCheckpoints"))
         and "i3DSum4(funj=>i3DEFixedkj(pj))" in compact(s("W0I3RightDefectPremixExpr"))
         and "defmass(j:ℕ):ℕ:=40320/j.factorial" in compact(mass)
         and "2*g^2*v^2*(v-1)" in compact(heads) and "-2*g*v*(2*v-1)*(v-2)" in compact(heads)
         and "2*(v-1)^2*(v-2)" in compact(heads),"fixed operand, measure, or grade")
    need("(quadraticStrippedCentreQ0ik).1*(13:ℤ)^(30-quadraticW0R0DenExponentik)" in
         compact(s("W0R0CommonTargetRead"))
         and "(quadraticStrippedCentreQ1i.succk).1*(13:ℤ)^(29-quadraticW0R1DenExponentik)" in
         compact(s("W0R1TargetRead"))
         and "quadraticW0R0SmallDen=13*quadraticW0R1SmallDen" in compact(s("W0R1TargetPalette")),
         "q0/q1 source scale or stripping")


def ingress(raw,h):
    s=lambda k:raw[path(k)].decode("utf-8")
    before,rows,children,pairs=(h[k] for k in ("before","rows_of","children","pairs"))
    source_guards(s,raw[PRE+"GradedIntegralWord.lean"].decode("utf-8"),
                  raw[PRE+"SDIRK8CleanOpeningArchiveQ0Factor.lean"].decode("utf-8"),before)
    p=s("W0R0DenominatorPalette")
    tok=before(p,"def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex")
    need(tok.startswith("![") and tok.endswith("]"),"immutable 13 palette outer shape")
    vals=tok[2:-1].split(",")
    need(len(vals)==30 and all(re.fullmatch(r"0x[0-9a-f]{1,28}",v) for v in vals),"13 palette tokens")
    p13=[1]
    for v in vals:
        u=mul(p13[-1],13)
        need(u==int(v,16),"13 palette mismatch")
        p13.append(u)
    d=mul(4,p13[18])
    d2=mul(d,d)
    d3=mul(d2,d)
    t=s("W0TapeInput")
    need(d==449821627807829572516 and "def quadraticW0Den : ℕ := 4*13^18" in t
         and before(t,"def quadraticW0CentreTape : Fin 4→ℤ :=","def quadraticW0JetNumerator")==
            "lets:ℤ:=13^18![6*s,11*s,0,-s]","actual first paid power")
    j=rows(before(s("JetLiteral"),"def quadraticJetLimbData : Fin 18 → Fin 4 → ℤ × ℕ :=",
                  "\nvariable {R :"),"!",18)
    p1=[(mul(6,p13[18]),mul(11,p13[18]),0,-p13[18])]
    for a in j[:N-1]:
        v=tuple(mul(n,div_exact(d,e)) for n,e in pairs(a))
        need(all(abs(x).bit_length()<=289 for x in v),"V first prefix bit cap")
        p1.append(v)
    bank=[p1]
    for k,digits in (("Square",103),("Cube",121)):
        q=before(s("W0"+k),f"def quadraticW0{k}Remainder : QuadraticTimeTapes :=",
                 f"def quadraticW0{k}Carry : QuadraticTimeTapes :=")
        b=[]
        for row in rows(q,"",4):
            v=row.split(",")
            need(len(v)==33 and all(re.fullmatch(rf"-?0x[0-9a-f]{{1,{digits}}}",x) for x in v[:N]),
                 "exact paid prefix tokens")
            b.append([check(int(x,16)) for x in v[:N]])
        bank.append(list(zip(*b)))
    need(all(len(v)==N for v in bank) and OBS["exact_divisions"]==60,"paid powers, no recomputation")
    qbranches=children(before(s("StrippedCentreData"),
        "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :=","\nend RKResearch"),3)
    rawq=[rows(qbranches[k],"!",30) for k in (0,1)]
    need(pairs(rawq[1][0])==[(0,1)]*4,"q1 before divX has literal constant zero")
    out=[]
    for k,size,width,pal in ((0,30,N,p),(1,29,N-1,s("W0R1TargetPalette"))):
        ix=rows(before(pal,f"def quadraticW0R{k}DenIndex : Fin {size}→Fin 4→Fin {size} :=",
                       f"def quadraticW0R{k}DenExponent"),"!",size)
        col=[]
        for i in range(width):
            ts=ix[i].split(",")
            need(len(ts)==4 and all(re.fullmatch(r"[0-9]{1,2}",v) for v in ts),"q palette index tokens")
            e=[int(v)+1 for v in ts]
            r=pairs(rawq[k][i+k])
            need(all(1<=v<=size and denominator==p13[v] for (_,denominator),v in zip(r,e)),
                 "q denominator not equal to the original palette entry")
            # L=13^30 for both: for k=1, 13 * 13^(29-e)=13^(30-e).
            col.append(tuple(mul(num,p13[30-v]) for (num,_),v in zip(r,e)))
        need(all(abs(v).bit_length()<=512 for a in col for v in a),"common q scale bit cap")
        out.append(col)
    need(len(out[0])==N and len(out[1])==N-1 and any(out[0][0]),"stripped q0 is not shifted")
    return d,d2,d3,bank,out[0],out[1]


def scale(k,a):
    return [tuple(mul(k,x) for x in p) for p in a]


def plus(a,b):
    return [tuple(check(x+y) for x,y in zip(p,q)) for p,q in zip(a,b)]


def minus(a,b):
    return [tuple(check(x-y) for x,y in zip(p,q)) for p,q in zip(a,b)]


def sh(a,k):
    need(0<=k<=N and len(a)==N,"time shift shape")
    return [Z]*k+a[:N-k]


def lin(c,a):
    z=[Z]*N
    for x,p in zip(c,a):
        if x:
            z=plus(z,scale(x,p))
    return z


def amplitudes(d,d2,d3,bank):
    a=[[(d3,0,0,0)]+[Z]*(N-1),scale(d2,bank[0]),scale(d,bank[1]),bank[2]]
    return lin((0,0,-2,2),a),lin((0,-4,10,-4),a),lin((-4,10,-8,2),a)


def direct_rows(a,m):
    A,B,C=a
    AB,BC=minus(A,B),minus(B,C)
    return [plus(plus(sh(scale(mul(-3,m[j+2]),A),2),
                      sh(scale(mul(2,m[j+3]),AB),1)),scale(m[j+4],BC)) for j in range(4)]


def push(v,weights):
    out=[Z]*N
    for p,(a,b,k) in zip(v,weights):
        if not (a or b):
            continue
        for i,(x,y,z,w) in enumerate(p[:N-k]):
            o=(check(-y-w),check(-mul(9,x)-z),check(y+mul(9,w)),check(x+z))
            out[i+k]=tuple(check(a0+mul(a,x0)+mul(b,y0))
                          for a0,x0,y0 in zip(out[i+k],(x,y,z,w),o))
    return out


def selected_product(a,b,n):
    # Exactly c1-c5 in the accepted quartic fold.
    o=[0]*n
    for i,(x,y,z,w) in enumerate(a[:n]):
        for j,(u,v,r,s) in enumerate(b[:n-i]):
            o[i+j]=check(o[i+j]+mul(x,v)+mul(y,u)-mul(z,s)-mul(w,r))
    return o


def direct(a,q0,q1,m):
    j=direct_rows(a,m)
    cl,hd=push(j,CLOCK),push(j,HEAD)
    l=selected_product(q0,cl,N)
    r=selected_product(q1,hd,N-1)
    return [check(x-y) for x,y in zip(l,[0]+r)]


def pulled_weights(m,weights):
    # Three explicit time grades; distribute small fixed weights before
    # operating on any signed tape. Zero fixed columns never enter.
    c=[[[0,0] for _ in range(3)] for _ in range(3)]
    for j,(x,y,s) in enumerate(weights):
        if not (x or y):
            continue
        g=(mul(-3,m[j+2]),mul(2,m[j+3]),m[j+4])
        for k,v in enumerate(g):
            l=c[k][s]
            l[0]=check(l[0]+mul(x,v))
            l[1]=check(l[1]+mul(y,v))
    return c


def independent(a,q0,q1,m,quad):
    # Pull both affine covectors into grade weights, unlike direct_rows/push.
    # Then use the separate descending raw-radical fold, not selected_product.
    A,B,C=a
    ws=(pulled_weights(m,CLOCK),pulled_weights(m,HEAD))
    out=([Z]*N,[Z]*N)
    for k,(g,p) in enumerate(zip((2,1,0),(A,minus(A,B),minus(B,C)))):
        for i,(x,y,z,w) in enumerate(p[:N-g]):
            o=(check(-y-w),check(-z-mul(x,9)),check(mul(w,9)+y),check(z+x))
            for s in range(min(3,N-g-i)):
                j=i+g+s
                for t in range(2):
                    l,r=ws[t][k][s]
                    v=out[t]
                    v[j]=tuple(check(c+mul(l,u)+mul(r,b)) for c,u,b in zip(v[j],(x,y,z,w),o))
    l=quad(q0,out[0],N,only_one=True)
    r=quad(q1,out[1],N-1,only_one=True)
    return [check(x-y) for x,y in zip(l,[0]+r)]


def emit(x):
    return f"""module

public import RKCert.ReviewedNative.{NS}I3RightDefectRowCheckpoints

@[expose] public section

/-! One candidate checkpoint, mixed frozen J, z¹ only. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0I3RightDefectPremixMixJOneRemainder : ZP :=
  [{",".join(map(hex,x))}]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    p=argparse.ArgumentParser(allow_abbrev=False)
    for k in ("repo","out","selector"):
        p.add_argument("--"+k,action="append",required=True)
    a=p.parse_args()
    need(len(a.repo)==len(a.out)==1 and a.selector==[SEL],"fixed mixed J row 1 / limb 1")
    root,out=Path(a.repo[0]),Path(a.out[0])
    need(root.is_absolute() and root.is_dir() and root.resolve()==root,"canonical source root")
    need(out.is_absolute() and out.parent.is_dir() and out.parent.resolve()==out.parent
         and not out.is_relative_to(root) and not os.path.lexists(out),"absent isolated output")
    need(len(PINS)==19,"exact source pin count")
    raw={k:pin(root,k,v) for k,v in PINS.items()}
    ib=sum(len(v) for v in raw.values())
    need(ib==195902 and ib<=CAPS["input_bytes"],"exact pinned input bytes")
    h=helpers(raw)
    d,d2,d3,powers,q0,q1=ingress(raw,h)
    m,mi=h["mass_routes"]()
    need(OBS["scalar_products"]==235 and OBS["exact_divisions"]==68,"input ledger")
    a=amplitudes(d,d2,d3,powers)
    need(OBS["scalar_products"]==939,"shared amp ledger")
    b=direct(a,q0,q1,m)
    need(OBS["scalar_products"]==3639,"direct mixed ledger")
    c=independent(a,q0,q1,mi,h["quad"])
    need(b==c and len(b)==N and OBS["scalar_products"]==6859 and OBS["exact_divisions"]==68
         and OBS["packed_products"]==0,"mixed frozen-J limb1 comparison")
    k=NS+"W0I3RightDefectPremixMixJOneData.lean"
    data=emit(b)
    order=(sha(data)+"  "+PRE+k+"\n").encode("ascii")
    receipt={
        "status":"PASS","selector":SEL,"retained":N,"operand":1,"radical_limb":1,
        "generator_sha256":sha(Path(__file__).read_bytes()),"data_sha256":sha(data),"order_sha256":sha(order),
        "windows":WINDOWS,"input_pins":PINS,"pinned_input_bytes":ib,"caps":CAPS,"observed":OBS,
        "ledger":{"ingress":235,"amps":704,"direct":2700,"independent":3220},
        "scope":"only premix mixed frozen J checkpoint z1; no HT replay, other operand, raw, F, or Lean",
    }
    rb=(json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(rb)<=CAPS["output_bytes"],"bounded exact output")
    out.mkdir()
    (out/k).write_bytes(data)
    (out/"ORDER.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(rb)
    print(f"PASS {SEL} 6859/0/68 bits {OBS['scalar_bits']} data {sha(data)} receipt {sha(rb)}")


if __name__=="__main__":
    main()
