#!/usr/bin/env python3
"""Only project the already emitted exact raw_D candidate and check its cubic Bezout."""
from hashlib import sha256
from pathlib import Path
import json
import sys

RECEIPT = "c9b8821389d290e451c46a89d39d6fb435d03f9a0ce5df82d8e3ebfc056e1aba"
GENERATOR = "b3b48fda01842077156945cbc3f2652a699c62650b32530d091febf727f13831"
DATA = "0b86d664ed3672b0f1f4ff47a6e45db616da9549133127ac22315aaa81447365"
P,U,L=1031,559,1470
SOURCE="ai-generated/lean/RKCert/ReviewedNative"
PINS={
 "SDIRK8CleanOpeningArchiveVerticalCenter1TensorFactor.lean":"31ad2fa8d4e5893d4ff88dc7ed1891e553e8574fa185df8e55086747bc36f4c2",
 "SDIRK8CleanOpeningArchiveVerticalCenter1A01SixModel.lean":"eaaafb1c523818d9271ae1e572dd74ae9f3fd7b9ffec1d970de3692fd10cce3c",
 "SDIRK8CleanOpeningArchiveVerticalCenter1A01GradedModel.lean":"aceb886d711ec477f321972c643996635b77d24af58b6de931468ce954b15cea",
 "SDIRK8CleanOpeningArchiveVerticalCenter1A01ResidueRead.lean":"d7fd0debc7527b50d77c578eaeca40ee58806888cf1c455c0b9283ce567b299b",
 "SDIRK8CleanOpeningArchiveVerticalCenter1I38ScaledCandidate.lean":"c4c1027ebdd5c980f71cad1fc7b2799aa60ba81e8639b277fb8934c67770c3a9",
}


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def check(path,pin,cap):
    require(path.is_file() and path.stat().st_size<=cap,f"{path.name}: size")
    data=path.read_bytes()
    require(sha256(data).hexdigest()==pin,f"{path.name}: SHA")
    return data


def trim(a):
    a=[x%P for x in a]
    while a and not a[-1]:
        a.pop()
    return a


def sub(a,b):
    return trim((a[j] if j<len(a) else 0)-(b[j] if j<len(b) else 0)
                for j in range(max(len(a),len(b))))


def mul(a,b):
    require(len(a)+len(b)<=8,"tiny product")
    if not a or not b:
        return []
    c=[0]*(len(a)+len(b)-1)
    for j,x in enumerate(a):
        for i,y in enumerate(b):
            c[j+i]+=x*y
    return trim(c)


def div(a,b):
    require(a and b and len(a)<=4 and len(b)<=4,"cubic division")
    q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        k=len(a)-len(b)
        z=a[-1]*pow(b[-1],-1,P)%P
        q[k]=z
        a=sub(a,[0]*k+[z*c for c in b])
    return trim(q),a


def main():
    require(len(sys.argv)==5,"usage: scale-d-residue.py <repo> <receipt> <candidate-lean> <absent-output>")
    repo,witness,data,out=map(Path,sys.argv[1:])
    require(repo.is_dir() and not out.exists() and not out.is_symlink(),"absent output")
    require(not out.resolve().is_relative_to(repo.resolve()),"out outside repo")
    for f,h in PINS.items():
        check(repo/SOURCE/f,h,65536)
    pack=json.loads(check(witness,RECEIPT,2*1024**2))
    check(data,DATA,512*1024)
    require(pack["generator_sha256"]==GENERATOR and pack["candidate_data_sha256"]==DATA
            and pack["low_degrees_nonzero"]==[] and pack["oriented_head_check"]["unit"],
            "accepted exact candidate")
    source=pack["raw_D"]
    raw=tuple(int(x) for x in source["numerator"])
    e=source["exponent"]
    require(len(raw)==6 and all(abs(x).bit_length()<=2048 for x in raw) and 0<=e<=47,"D packet shape")
    require((U*U-1-2*U)%P==0 and L%P!=0,"residue base and unit scale")
    C=trim([L*L*(111*U-268),L*5*(357-147*U),30*(36*U-96),1])
    require(C==pack["oriented_head_check"]["cubic"],"literal scaled monic cubic")
    f=trim([raw[2*j]+U*raw[2*j+1] for j in range(3)])
    a,b=C,f
    u,v=[],[1]
    t,s=[1],[]
    count=0
    while b:
        q,r=div(a,b)
        a,b=b,r
        u,v=v,sub(u,mul(q,v))
        t,s=s,sub(t,mul(q,s))
        count+=1
        require(count<=3,"cubic Bezout count")
    if len(a)!=1:
        raise ValueError(f"scoped stop: nonunit projected d, gcd={a}")
    d=pow(a[0],-1,P)
    u,t=trim([d*x for x in u]),trim([d*x for x in t])
    require(sub(mul(u,f),sub([1],mul(t,C)))==[],"signed d Bezout")
    x=[f"({z})" if z<0 else str(z) for z in raw]
    scalar=f"⟨(({x[0]},{x[1]}),({x[2]},{x[3]}),({x[4]},{x[5]})),{e}⟩"
    lean=("module\n\npublic import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01GradedModel\n\n"
          "@[expose] public section\n"
          "namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical\n\n"
          "def centerOneI38ScaleCandidate : A01Scaled := "+scalar+"\n"
          f"def centerOneI38ScaleResidue : List ℤ := {f}\n"
          f"def centerOneI38ScaleMultiplier : List ℤ := {u}\n"
          f"def centerOneI38ScaleCubicMultiplier : List ℤ := {t}\n\n"
          "end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical\n").encode()
    record={"input_sha256":RECEIPT,"data_sha256":DATA,"source_pins":PINS,
            "generator_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
            "lean_sha256":sha256(lean).hexdigest(),"cubic":C,"scale_exponent":e,
            "projected_scale_numerator":f,"scale_multiplier":u,"cubic_multiplier":t,
            "gcd":[1],"euclid_steps":count,"scope":"literal scale candidate only; no actual derivative identity"}
    out.mkdir()
    (out/"receipt.json").write_bytes((json.dumps(record,indent=2,sort_keys=True)+"\n").encode())
    (out/"SDIRK8CleanOpeningArchiveVerticalCenter1I38ScaleData.lean").write_bytes(lean)
    print("exact oriented unit data for literal d: "+str(f))


if __name__=="__main__":
    main()
