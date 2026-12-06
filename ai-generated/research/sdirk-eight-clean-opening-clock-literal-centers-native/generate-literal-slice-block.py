#!/usr/bin/env python3
"""Regenerate a bounded group of exact centered slice certificates from the pinned public verifier.

The original verifier computes the mixed block in basis 1,U, where U=1+sqrt(2).
Use only its exact literal input rows and convert a+bU to (a+b,b).
No expanded tensor, duplicate arithmetic table or Lean build is produced.
"""
import argparse, ast, re, subprocess
from hashlib import sha256
from pathlib import Path

PUBLIC = "2485ab5ea9f55e5a7365755b821ea9a8987ed56d"
PATH = "ai-generated/research/sdirk-eight-clean-opening-archive-infinity-centers-native/"
VERIFIER_SHA = "ba4d671421bce152046b8d971f094bdd049e64cd62521f482e53a6050f00d9e4"
RECEIPT_SHA = "26ae0425388a417f068f1669a474ca1333d9c096ee6b9e9cd4f1450c67828a83"
ROW_SHA = "e681ccdfbd9e385ac956d98de007a98c3289e47f03bb4530f766d92a8a0f6cf5"
RADIX = 2**192
CENTERS = {"zero": (0,1,12), "one": (1,1,3), "half": (1,2,3)}
NAMESPACE = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock"


def blob(repo, path):
    return subprocess.check_output(["git","-C",str(repo),"show",f"{PUBLIC}:{path}"])


def load(repo, center):
    src=blob(repo,PATH+"verify-infinity-centers.py")
    rec=blob(repo,PATH+"INFINITY-CENTER-CHECK.out")
    assert sha256(src).hexdigest()==VERIFIER_SHA and sha256(rec).hexdigest()==RECEIPT_SHA
    ns={"__name__":"_pinned_center_verifier","__file__":PATH+"verify-infinity-centers.py"}
    exec(compile(src,ns["__file__"],"exec"),ns)
    assert ns["PARENT"]=="829520b596858d8c833821510a765a829fb55c59"
    assert ns["SOURCE_SHA"]==ROW_SHA and ns["P"]==1031 and ns["U0"]==559
    # The recovery checkout has the byte-identical nineteen row sources at PUBLIC.
    # The original read_tensor itself verifies their historical basename aggregate.
    ns["PARENT"]=PUBLIC
    qs=ns["read_tensor"](repo)
    c,D,m=CENTERS[center]
    count,block=ns["mixed_block"](qs,c,D,m)
    text=rec.decode()
    pat=(rf"center {c}/{D} coordinate Y={D}V-{c} scale {D**18} m {m} exact lower zeros (\d+)\n"
         r"exact initial block sha256 ([0-9a-f]{64})\n"
         r"residue initial block \(ascending\) (\[[^\]]*\])")
    match=re.search(pat,text);assert match,(center,text)
    assert count==int(match[1])==m*(m+1)//2
    assert sha256("".join(f"{a} {b}\n" for a,b in block).encode()).hexdigest()==match[2]
    assert list(map(ns["residue"],block))==ast.literal_eval(match[3])
    return ns,qs,block


def scalar_check(ns,qs,c,D,m,r,z):
    """Independently check the same three small scalar gates before emitting Lean.

    This checks the integer values, not the native soundness theorem, which
    belongs to IntegerQuadraticAffineEnvelope.
    """
    j=m-r
    t=[[D**(18-k-i)*(row[42-r] if len(row)>42-r else 0)
        for i,row in enumerate(q)] for k,q in enumerate(qs)]
    add,mul=ns["add"],ns["mul"]
    def horner(x,p):
        out=(0,0)
        for a in reversed(p):out=add(a,mul(x,out))
        return out
    def nh(x,p):
        out=0
        for a in reversed(p):out=a+x*out
        return out
    # Scalar value at Y=RADIX, still in basis 1,U.
    a=(c+RADIX,D);b=(0,c+RADIX)
    v=horner(b,[horner(a,[(n,0) for n in row]) for row in t])
    coords=(v[0]+v[1],v[1])
    mod=RADIX**(j+1)
    assert all((w-RADIX**j*d)%mod==0 for w,d in zip(coords,z)),(c,D,r)
    # Nonnegative envelope in basis 1,sqrt(2), with weight |re|+2|im|.
    wa=abs(D+c)+2*abs(D)+1
    wb=3*abs(c)+3
    env=nh(wb,[nh(wa,list(map(abs,row))) for row in t])
    assert env+abs(z[0])+abs(z[1])<RADIX,(c,D,r)
    return (env+abs(z[0])+abs(z[1])).bit_length()


def generate(repo,center,start,stop):
    c,D,m=CENTERS[center]
    assert 0<=start<=stop<=m and (center!="zero" or start>0)
    ns,qs,block=load(repo,center)
    name=f"SDIRK8CleanOpeningClockLiteral{center.title()}{start:03d}{stop:03d}.lean"
    lines=["module","",
           "public import RKCert.ReviewedNative.SDIRK8CleanOpeningClockLiteralPilot","",
           "@[expose] public section","",
           "/-! Exact signed-radix checks on a bounded group of literal",
           "centered tensor slices. The original-tableau fit is separate. -/",
           f"namespace {NAMESPACE}",
           "open IntegerPolyRootReplay.QuadraticAffine Polynomial",""]
    bounds=[]
    for r in range(start,stop+1):
        j=m-r
        a,b=block[j];z=(a+b,b)
        bounds.append(scalar_check(ns,qs,c,D,m,r,z))
        t=f"{center}_slice_{r:03d}"
        v=f"{t}_boundary"
        lines.extend([
            f"def {v} : Base := ⟨{z[0]},{z[1]}⟩","",
            f"theorem {t}_bound : centeredBound opening {c} {D} {r} pilotRadix {v}=true := by decide","",
            f"theorem {t}_re : centeredRe opening {c} {D} {r} pilotRadix {j} {v}=true := by decide","",
            f"theorem {t}_im : centeredIm opening {c} {D} {r} pilotRadix {j} {v}=true := by decide","",
            f"theorem {t}_prefix :",
            f"    ∀n<{j+1},(centeredSlicePolynomial opening {c} {D} {r}).coeff n=if n={j} then {v} else 0 :=",
            f"  literal_slice_prefix opening {c} {D} {r} pilotRadix {j} {v}",
            f"    {t}_bound {t}_re {t}_im",""])
    lines.extend([f"end {NAMESPACE}",""])
    return name,"\n".join(lines).encode(),bounds


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",required=True,type=Path)
    p.add_argument("--center",required=True,choices=CENTERS)
    p.add_argument("--start",required=True,type=int)
    p.add_argument("--stop",required=True,type=int)
    p.add_argument("--output",required=True,type=Path)
    p.add_argument("--verify-only",action="store_true")
    a=p.parse_args()
    name,data,bounds=generate(a.repo,a.center,a.start,a.stop)
    assert a.output.name==name
    if a.verify_only: assert a.output.read_bytes()==data
    else:
        with a.output.open("xb") as f:f.write(data)
    print("PASS exact public input, boundary digest and scalar checks",
          a.center,a.start,a.stop,"max envelope bits",max(bounds),"source",sha256(data).hexdigest())


if __name__=="__main__":main()
