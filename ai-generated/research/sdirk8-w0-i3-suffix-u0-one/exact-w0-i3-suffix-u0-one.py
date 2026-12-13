#!/usr/bin/env python3
"""W=0 I3 suffix U0, z^1 only. No other band or incidence."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

PRE = "ai-generated/lean/RKCert/ReviewedNative/"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
ARC = "ai-generated/research/sdirk8-w0-i3-"
SEL = "w0-i3-suffix-u0-one"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectRowCheckpoints.lean": "198d461cdca98f3bd34601c2e130e3f6dd4c53d12a4f5bab78f694c02af513f7",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedChecked.lean": "22c5e47b60e69bc052e3fc26166a258121cda9c5fc86c24c03650b5371b95c60",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedTailRead.lean": "c01ef64c46b8f7f842d5db17fee87c4d83b5c539cdbd9ae249cc3165d4c02645",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedThreeData.lean": "4f7ed217fbfdff727229c998e3bfd4472bd8af73d46c7290da30cf9a14134d0c",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedTwoData.lean": "b8c1432c4ca2c091de95ebeae30dddb52af0b5daa3931c034a1ba41142fc878f",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedZeroData.lean": "d653f8cb1b7bda85c4b360e6b411aff094d52b024f39636a95ccab4c5273093e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassOneData.lean": "de8e7aadcade981791ed56da3045f4c043a84dd3803784e9e1eb5141146bf5ed",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedChecked.lean": "bd4a542762cd7a16d2a6cde7d9ac3e6aea5ec0c78637d07d5b8a16b52f96e898",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedTailRead.lean": "e5bdb200a145b0ba9202d998a3ddbc7d010e80f98c52e0cbe043c947003bb341",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedThreeData.lean": "14109a74abde58828507415cf2b030b859d8a5e7fd679c93e8099fc5d7b17256",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedTwoData.lean": "e6f9a2592dcc86e14a3d2472a699f6e4fb6802e45db79e18d00c2bf9d702b9c4",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedZeroData.lean": "74332ce7b5d4f88fc1380403780bc61b0af0413e669d858f37300186c3b5600d",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassOneData.lean": "624c59d2e5a244472ef63fee4ca0c0f34a85722fd5c66d16283a01b4c03f599b",
    "ai-generated/research/sdirk8-w0-i3-middle-left-mass-combined-tail/combined-three.ORDER.sha256": "84c4a219274d786d9d5ef3631d3ae96f64adef144346330412f348820ecb40e2",
    "ai-generated/research/sdirk8-w0-i3-middle-left-mass-combined-tail/combined-three.receipt.json": "d54b7a2c1adc90b9cb0a2b6dd66a3bef175147d3005330a08bda1400c03562af",
    "ai-generated/research/sdirk8-w0-i3-middle-left-mass-combined-tail/combined-two.ORDER.sha256": "e6562a78e140f29b33bee5d5c1a42525e4ee41a63a2d5961c025026e7d157e40",
    "ai-generated/research/sdirk8-w0-i3-middle-left-mass-combined-tail/combined-two.receipt.json": "b14c506d26f90ba6df528265c77966f5a38df12e7649a3f225b39c3730f51452",
    "ai-generated/research/sdirk8-w0-i3-middle-left-mass-combined-tail/combined-zero.ORDER.sha256": "955dbcbd089ab0fe29f433562eae840ce3e9a03af6b9fba549295253cae2be29",
    "ai-generated/research/sdirk8-w0-i3-middle-left-mass-combined-tail/combined-zero.receipt.json": "29ac91a14a1daab8f3d43442f587cacaeb2c9ef1d60d4220d7d5c6a072f06ae7",
    "ai-generated/research/sdirk8-w0-i3-middle-left-mass-one/ORDER.sha256": "28798f570da05f36f63bb0e46f21908f4205abd6e6112774992361468e3b9a82",
    "ai-generated/research/sdirk8-w0-i3-middle-left-mass-one/receipt.json": "defe9059e82cd35c1409ea7dbe72cba7d6f450e6a8b895cb9862f93010cee2cf",
    "ai-generated/research/sdirk8-w0-i3-right-mass-combined/ORDER.sha256": "7e553afa56fa86be502794b86469466dba7eaee3675e86bd44573ba64b5564ad",
    "ai-generated/research/sdirk8-w0-i3-right-mass-combined/receipt.json": "259f0d94fd4a16b22cf313d49042c979347d5b29776b6d1519fe60baf1c4f17a",
    "ai-generated/research/sdirk8-w0-i3-right-mass-one/ORDER.sha256": "f6e3f5dc56c03dc072a339142e465d42f7c5a2dfbad82f4197b06ca94deae556",
    "ai-generated/research/sdirk8-w0-i3-right-mass-one/receipt.json": "ec40b3b1c76377f18c739b190b10519e2817fddbc810678dcb26b5cb067ea376"
}
N = 16
BITS = 1664
MASK = (1 << BITS)-1
SIDES = ("MiddleLeft","Right")
KEYS = ("CombinedZero","One","CombinedTwo","CombinedThree")
PAIRS = ((0,1,1),(1,0,1),(2,3,-1),(3,2,-1))
CAPS = {"scalar_products":544,"packed_products":4,"exact_divisions":0,
        "scalar_bits":1664,"packed_bits":52000,"horner_steps":128,"balanced_digits":16,
        "input_file_bytes":65536,"input_bytes":131072,"output_bytes":16384}
OBS = {k:0 for k in CAPS if k not in ("input_file_bytes","input_bytes","output_bytes")}
INPUT_BYTES = 121267


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def path(k):
    return PRE+NS+k+".lean"


def tag(side,k):
    return "W0I3"+side+"Mass"+k


def pin(root,k,digest):
    f=root/k
    need(f.is_file() and not f.is_symlink() and f.resolve()==f
         and f.stat().st_size<=CAPS["input_file_bytes"],"immutable source "+k)
    b=f.read_bytes()
    need(len(b)<=CAPS["input_file_bytes"] and sha(b)==digest,"source digest "+k)
    return b


def bounded(x,k):
    bits=abs(x).bit_length()
    need(bits<=CAPS[k],"register cap "+k)
    OBS[k]=max(OBS[k],bits)
    return x


def tick(k):
    OBS[k]+=1
    need(OBS[k]<=CAPS[k],"operation cap "+k)


def prod(x,y,packed=False):
    tick("packed_products" if packed else "scalar_products")
    return bounded(x*y,"packed_bits" if packed else "scalar_bits")


def row(d):
    return (PINS[d]+"  "+d+"\n").encode("ascii")


def scope(raw):
    text=lambda k:"".join(raw[path(k)].decode("utf-8").split())
    for side in SIDES:
        x="quadratic"+tag(side,"")
        root=text(tag(side,"CombinedChecked"))
        mapping=text(tag(side,"CombinedTailRead"))
        need(x+"FullTape"+x+"CombinedZeroRemainder"+x+"CombinedTwoRemainder"+x+"CombinedThreeRemainder" in root
             and "![r0,"+x+"OneRemainder,r2,r3]" in mapping,"checked operand order and full tape")
        use="actual_quadratic_W0_I3_"+("left" if side=="MiddleLeft" else "right")+"_z_checked"
        need(use in root,"physical paid mass proof")
    for s,a in (("MiddleLeft","middle-left-mass-one"),("Right","right-mass-one")):
        d=path(tag(s,"OneData"))
        o=ARC+a+"/ORDER.sha256"
        r=json.loads(raw[ARC+a+"/receipt.json"])
        need(raw[o]==row(d) and (r["status"],r["retained"],r["radical_limb"],r["scale"])==
             ("PASS",N,1,"13^30*D^6"),"paid z¹ provenance")
        if s=="MiddleLeft":
            need((r["data_sha256"],r["order_sha256"])==(PINS[d],PINS[o]),"left pilot receipt chain")
    for j in (0,2,3):
        d=path(tag("MiddleLeft",KEYS[j]+"Data"))
        root=ARC+"middle-left-mass-combined-tail/"+KEYS[j].lower().replace("combined","combined-")
        o=root+".ORDER.sha256"
        r=json.loads(raw[root+".receipt.json"])
        need(raw[o]==row(d) and (r["status"],r["retained"],r["radical_limb"],r["data_sha256"],r["order_sha256"])==
             ("PASS",N,j,PINS[d],PINS[o]),"paid left tail order")
    root=ARC+"right-mass-combined/"
    o=root+"ORDER.sha256"
    r=json.loads(raw[root+"receipt.json"])
    ds=[path(tag("Right",KEYS[j]+"Data")) for j in (0,2,3)]
    need(raw[o]==b"".join(row(d) for d in ds) and r["status"]=="PASS" and r["order_sha256"]==PINS[o]
         and [(q["limb"],q["retained"],q["path"],q["data_sha256"]) for q in r["outputs"]]==
             [(j,N,d,PINS[d]) for j,d in zip((0,2,3),ds)],"paid right tail order")
    f=text("TimeCarry")
    need("![c00,.plus(c01)(c10)" in f and ".plus(c23)(c32),c33]" in f
         and ".minus(c1)(c5)" in f,"stock signed z¹ fold")
    beta=re.search(r"defquadraticI3DefectLiteralBase:ℕ:=0x(10+)abbrevQuadraticI3DefectRowExprs",
                   text("I3RightDefectRowCheckpoints"))
    need(beta is not None and beta[1]=="1"+"0"*432,"existing native radix 2^1728")


def inputs(raw):
    a=[]
    for side in SIDES:
        w=[]
        for k in KEYS:
            s=raw[path(tag(side,k+"Data"))].decode("utf-8")
            name="quadratic"+tag(side,k)+"Remainder"
            r=re.findall(r"(?m)^def "+re.escape(name)+r" : ZP :=\s*\[([^\[\]]*)\]",s)
            need(len(r)==1,"only the paid remainder, never the high tape")
            xs="".join(r[0].split()).split(",")
            need(len(xs)==N and all(re.fullmatch(r"-?0x[0-9a-f]{1,204}",x) for x in xs),
                 "signed source tape tokens")
            v=[bounded(int(x,16),"scalar_bits") for x in xs]
            need(all(abs(x).bit_length()<=813 for x in v),"guarded 813-bit source atoms")
            w.append(v)
        a.append(w)
    return a


def direct(a,b):
    r=[0]*N
    for j,k,sgn in PAIRS:
        for i,x in enumerate(a[j]):
            for l,y in enumerate(b[k][:N-i]):
                m=prod(x,y)
                r[i+l]=bounded(r[i+l]+(m if sgn==1 else -m),"scalar_bits")
    return r


def pack(r):
    z=0
    for c in reversed(r):
        tick("horner_steps")
        z=bounded((z<<BITS)+c,"packed_bits")
    return z


def independent(a,b):
    x=tuple(pack(v) for v in a)
    y=tuple(pack(v) for v in b)
    lo=bounded(prod(x[0],y[1],True)+prod(x[1],y[0],True),"packed_bits")
    hi=bounded(prod(x[2],y[3],True)+prod(x[3],y[2],True),"packed_bits")
    p=bounded(lo-hi,"packed_bits")
    out=[]
    for _ in range(N):
        tick("balanced_digits")
        c=p&MASK
        if c >= 1<<(BITS-1):
            c-=1<<BITS
        need(abs(c).bit_length()<=1632,"unique bounded signed low digit")
        out.append(bounded(c,"scalar_bits"))
        s=bounded(p-c,"packed_bits")
        need((s&MASK)==0,"exact signed digit removal")
        p=s>>BITS
    return out


def data(r):
    return f"""module

public import RKCert.ReviewedNative.IntegerPolyRootReplay

@[expose] public section

/-! One candidate for the original W=0 suffix U₀, z¹, width sixteen. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open IntegerPolyRootReplay (ZP)

def quadraticW0I3SuffixU0OneRemainder : ZP :=
  [{",".join(map(hex,r))}]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    p=argparse.ArgumentParser(allow_abbrev=False)
    for k in ("repo","out","selector"):
        p.add_argument("--"+k,action="append",required=True)
    y=p.parse_args()
    need(len(y.repo)==len(y.out)==1 and y.selector==[SEL],"exact single U0/z1 selector")
    root,out=Path(y.repo[0]),Path(y.out[0])
    need(root.is_absolute() and root.is_dir() and root.resolve()==root,"canonical source root")
    need(out.is_absolute() and out.parent.is_dir() and out.parent.resolve()==out.parent
         and not out.is_relative_to(root) and not os.path.lexists(out),"absent isolated output")
    raw={k:pin(root,k,v) for k,v in PINS.items()}
    size=sum(map(len,raw.values()))
    need(len(raw)==26 and size==INPUT_BYTES and size<=CAPS["input_bytes"],"exact pin count/bytes")
    scope(raw)
    a,b=inputs(raw)
    r=direct(a,b)
    q=independent(a,b)
    need(r==q and len(r)==N and all(OBS[k]==CAPS[k] for k in
         ("scalar_products","packed_products","exact_divisions","horner_steps","balanced_digits")),
         "exact 16 coefficient comparisons and fixed ledger")
    k=NS+"W0I3SuffixU0OneData.lean"
    d=data(r)
    o=(sha(d)+"  "+PRE+k+"\n").encode("ascii")
    w={"status":"PASS","selector":SEL,"band":0,"radical_limb":1,"retained":N,"independent_matches":16,
       "generator_sha256":sha(Path(__file__).read_bytes()),"data_sha256":sha(d),"order_sha256":sha(o),
       "input_pins":PINS,"pinned_input_bytes":size,"pure_radix_bits":BITS,"stock_radix_bits":1728,
       "caps":CAPS,"observed":OBS,"scope":"only width16 U0 = Lz times P, z1; candidate, not native"}
    wb=(json.dumps(w,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(len(d)+len(o)+len(wb)<=CAPS["output_bytes"],"output byte cap")
    out.mkdir()
    (out/k).write_bytes(d)
    (out/"ORDER.sha256").write_bytes(o)
    (out/"receipt.json").write_bytes(wb)
    print(f"PASS {SEL} 544/4/0 bits {OBS['scalar_bits']}/{OBS['packed_bits']} data {sha(d)} receipt {sha(wb)}")


if __name__=="__main__":
    main()
