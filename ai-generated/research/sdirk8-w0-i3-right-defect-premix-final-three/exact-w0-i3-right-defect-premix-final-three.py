#!/usr/bin/env python3
"""Only the other three width-16 terminal limbs from the paid premix operand bank."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

PRE = "ai-generated/lean/RKCert/ReviewedNative/"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
ARC = "ai-generated/research/sdirk8-w0-i3-right-defect-"
SEL = "w0-right-defect-premix-final-three"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectExpr.lean": "80b60692838763be9a3102de2e074ffd8d903f30d527f50cade510e923c50933",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectRowCheckpoints.lean": "198d461cdca98f3bd34601c2e130e3f6dd4c53d12a4f5bab78f694c02af513f7",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectActualXFExpr.lean": "6cc7770c5d4dce3c1a014a71e4d6d16ea39061aa736a68ae89b1fd40c5400c86",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectOneData.lean": "f9d91da75be54da84c70963a7a6b9777efc8f5fdda738a7e4d613d79d6512c14",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixHTOneData.lean": "44a45347d1cdfad957c4b150391d32e058f53cacd6dce7dda5fe8d1fea2a3621",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixMixJOneData.lean": "db9b4f6cc999c247a067ea0b52f8c62588f9988da3dc36009fc7e27afb8088dd",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixOneActual.lean": "f12a58a6060a01b7c270510de1dfc458a74a3679495107374174c818b8dbdb2e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixOneTerminal.lean": "eb027b1b37b6fc589cd63775e7411f9ff6498a121bb6da9fe9764894cd343bea",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixOperandCoverage.lean": "ca67c4390ef9c9a69c20e93761a850e5911f40d0ac4673f698b635c297494789",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixOperandsTailData.lean": "ad23858bddfea05ceb160d300dfcda44fee64f795859c6b7a59c762ce17fa0fb",
    "ai-generated/research/sdirk8-w0-i3-right-defect-one/ORDER.sha256": "8a43ea6851e3c83fbb58cdce4c49a04582f68c26b09892bfcd978751d8bdd628",
    "ai-generated/research/sdirk8-w0-i3-right-defect-one/receipt.json": "4561086a78cd87acfe1f5297770f6f02398e9528fd58ded2cbcce6da7eafd527",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-ht-one/ORDER.sha256": "147cf0318054feb5c26cde9efc2bb9e4a9d8b8d2005faebc2354da5f95f62fac",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-ht-one/receipt.json": "9c0a330f6b73ab7e09bd0ecf745fb6962f7c5aa83b4f008de8f298f9328a30ac",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-mixj-one/ORDER.sha256": "bb8f66353a51b447089a15aa2d7334c0eb7962cb6e38da02c230fd51e180b80c",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-mixj-one/receipt.json": "d3ad517a8979000f34b6c9b5355c1b57e28112378b77dae329e80f9784f6cad9",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-operands-tail/ORDER.sha256": "7f796e8bc88d9d456d0f499a78f0dfd2017068aa3f0bb4f97245fdc0358c83be",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-operands-tail/PROOF_ORDER.sha256": "ea8eaf405960d1fe7ef0db3c97c3c41dbc5c8da46a36cb40ee71774a50a7b82c",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-operands-tail/exact-w0-i3-right-defect-premix-operands-tail.py": "16f3b9bebd8e0324aefe04609922f786b9c288a90146413121608b41819a88ac",
    "ai-generated/research/sdirk8-w0-i3-right-defect-premix-operands-tail/receipt.json": "9aadcd68f55352f38e8fc3f5c4e29da720c61fc0f24c7183931d53452959e22c"
}
N = 16
J = (0,2,3)
RAW = (0,2,3,4,5,6)
BITS = 1024
MASK = (1 << BITS)-1
OPERAND_LIMIT = 490
CAPS = {"scalar_products":3904,"packed_products":31,"scalar_bits":1024,"packed_bits":32768,
        "horner_steps":256,"balanced_digits":48,"exact_divisions":0,
        "per_input_bytes":32768,"input_bytes":131072,"output_bytes":24576}
OBS = {k:0 for k in CAPS if k not in ("per_input_bytes","input_bytes","output_bytes")}
EXPECTED_INPUT = 94046


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def prefix(k):
    return PRE+NS+k+".lean"


def sha(b):
    return hashlib.sha256(b).hexdigest()


def pin(root,k,digest):
    f=root/k
    need(f.is_file() and not f.is_symlink() and f.resolve()==f
         and f.stat().st_size<=CAPS["per_input_bytes"],"immutable input "+k)
    b=f.read_bytes()
    need(len(b)<=CAPS["per_input_bytes"] and sha(b)==digest,"input digest "+k)
    return b


def tick(k):
    OBS[k]+=1
    need(OBS[k]<=CAPS[k],"operation cap "+k)


def bounded(n,k):
    bits=abs(n).bit_length()
    need(bits<=CAPS[k],"register cap "+k)
    OBS[k]=max(OBS[k],bits)
    return n


def smul(a,b):
    tick("scalar_products")
    return bounded(a*b,"scalar_bits")


def pmul(a,b):
    tick("packed_products")
    return bounded(a*b,"packed_bits")


def add(a,b):
    return bounded(a+b,"scalar_bits")


def before(t,key):
    end="\nend RKResearch."
    need(t.count(key)==1 and t.count(end)==1 and t.index(key)<t.index(end),"literal data section")
    return "".join(t.split(key,1)[1].split(end,1)[0].split())


def data_values(x):
    z=x.split(",")
    need(len(z)==N and all(re.fullmatch(r"-?0x[0-9a-f]{1,123}",a) for a in z),"signed operand tape shape")
    a=[bounded(int(y,16),"scalar_bits") for y in z]
    need(all(abs(y).bit_length()<=OPERAND_LIMIT for y in a),"input 490-bit proof budget")
    return a


def scope(raw):
    cases=[("premix-ht-one","PremixHTOneData",0),("premix-mixj-one","PremixMixJOneData",1),
           ("premix-operands-tail","PremixOperandsTailData",None),("one","OneData",None)]
    rb=[]
    for arc,name,i in cases:
        d=prefix("W0I3RightDefect"+name)
        o=ARC+arc+"/ORDER.sha256"
        r=json.loads(raw[ARC+arc+"/receipt.json"])
        need(raw[o]==(PINS[d]+"  "+d+"\n").encode("ascii")
             and (r["status"],r["data_sha256"],r["order_sha256"])==("PASS",PINS[d],PINS[o]),
             "data order/receipt provenance")
        if i is not None:
            need((r["operand"],r["radical_limb"],r["retained"])==(i,1,N),"paid operand reference")
        rb.append(r)
    bank=rb[2]
    need(bank["fresh_signed_coefficients"]==bank["paired_independent_comparisons"]==224
         and bank["observed"]["scalar_bits"]==OPERAND_LIMIT
         and bank["generator_sha256"]==PINS[ARC+"premix-operands-tail/exact-w0-i3-right-defect-premix-operands-tail.py"]
         and bank["existing_references"]==[[0,1],[1,1]]
         and (rb[3]["radical_limb"],rb[3]["retained"])==(1,15),"accepted bank and old target scope")
    k=prefix("W0I3RightDefectPremixOperandCoverage")
    po=raw[ARC+"premix-operands-tail/PROOF_ORDER.sha256"]
    need(len(po.splitlines())==15 and po.endswith((PINS[k]+"  "+k+"\n").encode("ascii")),
         "native operand coverage order")
    c=lambda k:"".join(raw[prefix(k)].decode("utf-8").split())
    need("![i3DEPremixDot0T,i3DEPremixMixJ,i3DEPremixDot0J,i3DEPremixMixT]" in c("I3RightDefectRowCheckpoints")
         and "i3DSub(i3DMul(p0)(p1))(i3DMul(p2)(p3))" in c("I3RightDefectRowCheckpoints")
         and "![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),"
             ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]" in c("I3RightDefectExpr")
         and "quadraticI3DefectTerminalCheck16quadraticW0I3RightDefectPremixOperandTapes1"
             "(shiftquadraticW0I3RightDefectOneRemainder1)" in c("W0I3RightDefectPremixOneTerminal"),
         "paid source order, signs, old selected terminal")


def inputs(raw):
    txt=lambda k:raw[prefix("W0I3RightDefect"+k)].decode("utf-8")
    tags=("HTOne","MixJOne")
    names=tuple("quadraticW0I3RightDefectPremix"+k+"Remainder" for k in tags)
    old=[]
    for tag,k in zip(tags,names):
        z=before(txt("Premix"+tag+"Data"),"def "+k+" : ZP :=")
        need(z.startswith("[") and z.endswith("]"),"old operand data shape")
        old.append(data_values(z[1:-1]))
    body=before(txt("PremixOperandsTailData"),
                "def quadraticW0I3RightDefectPremixOperandTapes : QuadraticI3DefectRowTapes :=")
    pos=0
    def eat(word):
        nonlocal pos
        need(body.startswith(word,pos),"fixed operand order")
        pos+=len(word)
    out=[]
    eat("![")
    for i in range(4):
        eat("![")
        row=[]
        for j in range(4):
            if i in (0,1) and j==1:
                eat(names[i])
                row.append(old[i])
            else:
                eat("[")
                end=body.find("]",pos)
                need(end>pos,"operand tape closing bracket")
                row.append(data_values(body[pos:end]))
                pos=end+1
            if j!=3:
                eat(",")
        eat("]")
        out.append(row)
        if i!=3:
            eat(",")
    eat("]")
    need(pos==len(body),"trailing operand source")
    return out


def raw_direct(p,q):
    a={w:[0]*N for w in RAW}
    for j in range(4):
        for k in range(4):
            if j+k not in a:
                continue
            r=a[j+k]
            for s,u in enumerate(p[j]):
                for t,v in enumerate(q[k][:N-s]):
                    r[s+t]=add(r[s+t],smul(u,v))
    out={j:[] for j in J}
    for i in range(N):
        c={w:a[w][i] for w in RAW}
        t=smul(10,c[6])
        out[0].append(add(add(c[0],-c[4]),-t))
        out[2].append(add(add(c[2],smul(10,add(c[4],t))),-c[6]))
        out[3].append(add(c[3],smul(10,c[5])))
    return out


def pack(p):
    e=0
    for x in reversed(p):
        tick("horner_steps")
        e=bounded((e<<BITS)+x,"packed_bits")
    return e


def independent(a):
    # Horner and integer multiplication independently recover the whole
    # selected time prefixes. Subtract before descending the radical degree.
    x,y,z,w=tuple(tuple(pack(v) for v in r) for r in a)
    c={}
    for d in RAW:
        v=0
        for j in range(max(0,d-3),min(3,d)+1):
            v=bounded(v+pmul(x[j],y[d-j]),"packed_bits")
            v=bounded(v-pmul(z[j],w[d-j]),"packed_bits")
        c[d]=v
    for d in (6,5,4):
        c[d-2]=bounded(c[d-2]+pmul(10,c[d]),"packed_bits")
        if d!=5:
            c[d-4]=bounded(c[d-4]-c[d],"packed_bits")
    r={j:[] for j in J}
    for j in J:
        p=c[j]
        for _ in range(N):
            tick("balanced_digits")
            low=p&MASK
            if low >= 1<<(BITS-1):
                low-=1<<BITS
            need(abs(low).bit_length()<=993,"signed digit bound")
            r[j].append(bounded(low,"scalar_bits"))
            t=bounded(p-low,"packed_bits")
            need((t&MASK)==0,"exact signed digit removal")
            p=t>>BITS
    return r


def data(a):
    name="quadraticW0I3RightDefectOneRemainder"
    slots=[name if j==1 else "["+",".join(map(hex,a[j][1:]))+"]" for j in range(4)]
    lit=",\n    ".join(slots)
    return f"""module

public import RKCert.ReviewedNative.{NS}I3RightDefectRowCheckpoints
public import RKCert.ReviewedNative.{NS}W0I3RightDefectOneData

@[expose] public section

/-! Three fresh length-15 defect limbs and the original z¹ by reference. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0I3RightDefectPremixFinalTape : QuadraticTimeTapes :=
  ![{lit}]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    p=argparse.ArgumentParser(allow_abbrev=False)
    for k in ("repo","out","selector"):
        p.add_argument("--"+k,action="append",required=True)
    x=p.parse_args()
    need(len(x.repo)==len(x.out)==1 and x.selector==[SEL],"fixed three-terminal-only selector")
    root,out=Path(x.repo[0]),Path(x.out[0])
    need(root.is_absolute() and root.is_dir() and root.resolve()==root,"canonical source root")
    need(out.is_absolute() and out.parent.is_dir() and out.parent.resolve()==out.parent
         and not out.is_relative_to(root) and not os.path.lexists(out),"absent isolated output")
    raw={k:pin(root,k,v) for k,v in PINS.items()}
    ibytes=sum(map(len,raw.values()))
    need(len(raw)==20 and ibytes==EXPECTED_INPUT and ibytes<=CAPS["input_bytes"],"exact source count/bytes")
    scope(raw)
    a=inputs(raw)
    p,q=raw_direct(a[0],a[1]),raw_direct(a[2],a[3])
    r={j:[add(u,-v) for u,v in zip(p[j],q[j])] for j in J}
    need(OBS["scalar_products"]==3904 and OBS["packed_products"]==0,"direct ledger")
    s=independent(a)
    need(r==s and all(len(r[j])==N and r[j][0]==0 for j in J)
         and all(OBS[k]==CAPS[k] for k in ("scalar_products","packed_products","horner_steps",
             "balanced_digits","exact_divisions")),"48 comparisons and 3 required leading zeros")
    k=NS+"W0I3RightDefectPremixFinalTailData.lean"
    d=data(r)
    order=(sha(d)+"  "+PRE+k+"\n").encode("ascii")
    receipt={"status":"PASS","selector":SEL,"limbs":J,"extraX_width":N,"defect_width":15,
             "compared":48,"leading_zeros":3,"fresh_coefficients":45,"old_F_1":"reference only",
             "generator_sha256":sha(Path(__file__).read_bytes()),"data_sha256":sha(d),
             "order_sha256":sha(order),"input_pins":PINS,"pinned_input_bytes":ibytes,
             "caps":CAPS,"observed":OBS,"scope":"three terminal lifts only; not actual Lean, marked or I3"}
    rb=(json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(len(d)+len(order)+len(rb)<=CAPS["output_bytes"],"output byte cap")
    out.mkdir()
    (out/k).write_bytes(d)
    (out/"ORDER.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(rb)
    print(f"PASS {SEL} 3904/31/0 bits {OBS['scalar_bits']}/{OBS['packed_bits']} data {sha(d)} receipt {sha(rb)}")


if __name__=="__main__":
    main()
