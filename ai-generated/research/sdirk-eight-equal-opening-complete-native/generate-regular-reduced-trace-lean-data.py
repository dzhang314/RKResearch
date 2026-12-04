"""Emit proof modules parameterized by the checked regular small-trace DAG."""
import argparse,json
from hashlib import sha256
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("receipt",type=Path)
p.add_argument("out",type=Path)
a=p.parse_args()
d=json.loads(a.receipt.read_bytes())
assert sha256(a.receipt.read_bytes()).hexdigest()=="7547fe4bc1212f915ea943f826e1977a423dd0e978c2b18737e1fd5c89d04ab0"
assert d["prime"]==17 and len(d["modulus"])==285 and d["carrier"][-1]==[1]
S=a.out
S.mkdir(exist_ok=True,parents=True)
NS="RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening"
W="RKCert.ReviewedNative."
out=[]
j=lambda a:json.dumps(a,separators=(",",":"))
baseopen="""open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock.KroneckerSource RegularClock.FrontClock.Split337
"""
resopen=baseopen+"open BivariateResidue NativePencilProjection\n"
def put(stem,imports,body,opens=baseopen,otherimports=""):
    im="".join(f"public import {W}{x}\n"for x in imports)
    f=S/(stem+".lean")
    f.write_text(f"module\n\n{im}{otherimports}\n@[expose] public section\nnamespace {NS}\n\n{opens}\n{body}\nend {NS}\n")
    out.append(f)
    return stem

def packed_value(v):
    if len(v)<10:return j(v)
    bits=(max(abs(x).bit_length() for x in v)+8)//8*8
    radix=1<<bits;off=1<<(bits-1)
    n=sum((a+off)<<(bits*i)for i,a in enumerate(v))
    assert all(0<=a+off<radix for a in v)
    # Print fixed-width bases as hexadecimal literals, not as powers.
    return f"unpackResidue 0x{radix:x} 0x{off:x} {len(v)} 0x{n:x}"

def collit(v):
    if len(v)<=32:return packed_value(v)
    return "List.flatten ["+",".join(packed_value(v[i:i+32]) for i in range(0,len(v),32))+"]"

def defs_tensor(tag,T):
    names=[f"{tag}c{i:02d}" for i in range(len(T))]
    return "\n".join(f"def {k} : ZP := {collit(v)}"for k,v in zip(names,T))+f"\ndef {tag} : Tensor := [{', '.join(names)}]\n"

leafs=["J","S","Q0","Q1","Q2","Q3"]
mod="SDIRK8RegularNegativeCompactModuli"
stage={}

def genData(name,res,ws=None):
    tag=f"SDIRK8RegularNegativeCompactData{name.capitalize()}"
    body=defs_tensor(f"res{name}",res)
    if ws:
        for i,L in enumerate(ws["w"]):
            body+=defs_tensor(f"wit{name}pt{i}",L)
        body+=f"def wit{name} : IdealWitness := ⟨wit{name}pt0,wit{name}pt1,wit{name}pt2⟩\n"
    f=put(tag,[mod],body,opens=resopen)
    stage[name]=f
    return f

for name in leafs:
    genData(name,d["residue"][name],d["witnesses"][name])
for name,op,left,right in d["dag"]:
    genData(name,d["residue"][name],d["witnesses"].get(name))
genData("inverse",d["inverse"],d["witnesses"]["inverse"])
body="""def restwo : Tensor := [[2]]
def resfour : Tensor := [[4]]
def reseight : Tensor := [[8]]

theorem readtwo {R : Type*} [CommRing R] (u g : R) :
    Kronecker.value u g graphtwo=evaluate u g restwo := by
  change Kronecker.value u g (intC 2)=_
  simp only [intC_value,restwo,evaluate,IntegerPolyRootReplay.eval,mul_zero,add_zero]

theorem readfour {R : Type*} [CommRing R] (u g : R) :
    Kronecker.value u g graphfour=evaluate u g resfour := by
  change Kronecker.value u g (intC 4)=_
  simp only [intC_value,resfour,evaluate,IntegerPolyRootReplay.eval,mul_zero,add_zero]

theorem readeight {R : Type*} [CommRing R] (u g : R) :
    Kronecker.value u g grapheight=evaluate u g reseight := by
  change Kronecker.value u g (intC 8)=_
  simp only [intC_value,reseight,evaluate,IntegerPolyRootReplay.eval,mul_zero,add_zero]
"""
put("SDIRK8RegularNegativeCompactReducedConstants",
    [mod,"SDIRK8RegularNegativeReducedTrace"],body,opens=resopen)
manifest="".join(sha256(f.read_bytes()).hexdigest()+"  "+f.name+"\n"for f in out)
(S/"COMPILE-DATA-ORDER").write_text(manifest)
print(len(out),"data or constant sources",sha256(manifest.encode()).hexdigest())
