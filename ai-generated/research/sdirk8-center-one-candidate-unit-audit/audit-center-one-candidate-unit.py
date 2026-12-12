#!/usr/bin/env python3
"""Pure unit audit of the pinned scaled candidate modulo the original h1."""
import ast
import hashlib
import json
import re
import sys
from pathlib import Path

P, D, N = 1031, 33, 65
B, BITS, WIDTH = 1 << 36, 2440, 6
AUDIT_SHA = "6352f02a86bc489c0f4999e826d41b4dee4fa3932347254b537f244e6d445101"
CANDIDATE_SHA = "8258a3698ce6746ebc156f2dc2acc1e357441170be2dd6dc2cfadc5d38bfe483"
H1_NAME = "SDIRK8CleanOpeningArchiveVerticalCenter1H1Factor.lean"
H1_SHA = "083e434d6ba347342e10a2dcad15277db404554a7d2af915b91f3a9821a27d11"
SRC = Path("ai-generated/lean/RKCert/ReviewedNative")


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(blob):
    return hashlib.sha256(blob).hexdigest()


def json_bytes(obj):
    return (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode("utf-8")


def coeffs(v, n, label):
    need(type(v) is list and len(v) == n and
         all(type(a) is int and 0 <= a < P for a in v), "bad coefficient input " + label)
    return v


def trim(v):
    while v and v[-1] == 0:
        v.pop()
    return v


def sub(a,b):
    n=max(len(a),len(b))
    need(n<=N,"subtraction outside slot cap")
    return trim([((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%P for i in range(n)])


def sc(n,v):
    return trim([(n*x)%P for x in v])


def mul(a,b):
    if not a or not b:
        return []
    n=len(a)+len(b)-1
    need(n<=N,"modular product exceeds 65 slots")
    v=[0]*n
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]=(v[i+j]+x*y)%P
    return trim(v)


def inv(a):
    b=pow(a,-1,P)
    need(a*b%P==1,"leading coefficient inverse failed")
    return b


def divide(a,b):
    need(b and b[-1]!=0 and len(a)<=N and len(b)<=N,"bad divisor")
    v=list(a)
    unit=inv(b[-1])
    n=max(0,len(a)-len(b)+1)
    q=[0]*n
    for j in range(n-1,-1,-1):
        q[j]=v[j+len(b)-1]*unit%P
        for k,x in enumerate(b):
            v[j+k]=(v[j+k]-q[j]*x)%P
    need(not any(v[len(b)-1:]),"top did not cancel")
    return trim(q),trim(v)


def gcd_and_right_bezout(h,r):
    a,b=trim(list(h)),trim(list(r))
    s,t=[],[1]
    steps=0
    degree_path=[]
    while b:
        need(len(a)>=len(b) and steps<D+1,"Euclidean budget/decreasing order failed")
        degree_path.append(len(b)-1)
        q,c=divide(a,b)
        need(len(c)<len(b),"Euclidean degree did not decrease")
        a,b=b,c
        s,t=t,sub(s,mul(q,t))
        steps+=1
    unit=inv(a[-1])
    return sc(unit,a),sc(unit,s),steps,degree_path


def at(v,x):
    h=0
    for a in reversed(v):
        h=(x*h+a)%P
    return h


def companion_product(r,u,h):
    a=r+[0]*(D-len(r))
    b=u+[0]*(D-len(u))
    need(len(a)==D and len(b)==D,"wrong companion operand length")
    v=[0]*D
    for z in reversed(b):
        top=v[-1]
        v=[((v[i-1] if i else 0)-top*h[i]+z*a[i])%P for i in range(D)]
    return v


def bounded(n):
    need(abs(n).bit_length()<=BITS,"packing exceeds bit cap")
    return n


def pack(v):
    need(len(v)<=N,"packing exceeds 65 slots")
    h=0
    for a in reversed(v):
        h=bounded(B*h+a)
    return h


def digits(n):
    out=[]
    while n and len(out)<N:
        n,a=divmod(n,B)
        need(a!=B//2,"balanced digit ambiguous")
        if a>B//2:
            n+=1
            a-=B
        out.append(a)
    need(n==0,"balanced carry exceeds 65 slots")
    return out


def blocks(v):
    return [v[i:i+WIDTH] for i in range(0,len(v),WIDTH)]


def main():
    need(len(sys.argv)==4,"usage: audit-center-one-candidate-unit.py ROOT PINNED_AUDIT_RECEIPT ABSENT_OUTPUT")
    root=Path(sys.argv[1]).resolve(strict=True)
    audit_path=Path(sys.argv[2]).resolve(strict=True)
    out_arg=Path(sys.argv[3])
    need(out_arg.is_absolute() and out_arg.name not in ("",".",".."),"output must be absolute")
    out=out_arg.parent.resolve(strict=True)/out_arg.name
    need(out!=root and root not in out.parents,"output inside source checkout")
    need(not out.exists() and not out.is_symlink(),"output must be absent")
    audit_bytes=audit_path.read_bytes()
    need(sha(audit_bytes)==AUDIT_SHA,"pure audit receipt hash mismatch")
    audit=json.loads(audit_bytes)
    r=coeffs(audit["scaled_candidate"],D,"scaled candidate")
    need(sha(json_bytes(r))==CANDIDATE_SHA and audit["source_pins"][H1_NAME]==H1_SHA,
         "candidate or modulus provenance mismatch")
    hsource=(root/SRC/H1_NAME).read_bytes()
    need(sha(hsource)==H1_SHA,"canonical H1Factor hash mismatch")
    hmatches=re.findall(r"^def monicComplement : ZP :=\s*(\[[^\[\]\n]*\])$",
                         hsource.decode("utf-8"),re.M)
    need(len(hmatches)==1,"not one original monic complement literal")
    h=coeffs(ast.literal_eval(hmatches[0]),D+1,"original h1")
    need(h[-1]==1,"h1 is not monic")
    gcd,u,steps,degree_path=gcd_and_right_bezout(h,r)
    rec={"status":"pure candidate quotient audit only; actual minor not identified by this script",
         "input_audit_receipt_sha256":AUDIT_SHA,"scaled_candidate_sha256":CANDIDATE_SHA,
         "original_h1_source_sha256":H1_SHA,"h1_coefficients_sha256":sha(json_bytes(h)),
         "characteristic":P,"modulus_degree":D,"gcd":gcd,"euclid_steps":steps,
         "euclid_divisor_degrees":degree_path,"independent_scalar_points":N}
    if gcd==[1]:
        _,a=divide(u,h)
        b,rem=divide(sub([1],mul(r,a)),h)
        need(not rem and 1<=len(a)<=33 and len(b)<=32,"Bézout witness has wrong size or remainder")
        for x in range(N):
            need((at(r,x)*at(a,x)+at(h,x)*at(b,x))%P==1,"independent Bézout scalar check failed")
        need(companion_product(r,a,h)==[1]+[0]*(D-1),"independent companion inverse check failed")
        p0=bounded(pack(r)*pack(a))
        p1=bounded(pack(h)*pack(b))
        k0,extra=divmod(bounded(bounded(p0+p1)-1),P)
        need(extra==0,"integer packed discrepancy is not divisible by prime")
        k=digits(k0)
        need(bounded(p0+p1)==bounded(1+bounded(P*pack(k))),"exact signed integer carry replay failed")
        w=sum(r)*sum(a)+sum(h)*sum(b)+1+P*sum(map(abs,k))
        need(w<B,"strict packed norm bound failed")
        rec.update({"candidate_is_unit":True,"inverse_blocks":blocks(a),
                    "modulus_multiplier_blocks":blocks(b),"signed_carry_blocks":blocks(k),
                    "witness_slots":[len(a),len(b),len(k)],"radix":B,"packed_bit_cap":BITS,
                    "chunk_width":WIDTH,"strict_total_weight":w,
                    "companion_product_checked":True})
    else:
        need(len(gcd)>=2 and gcd[-1]==1,"nonunit branch lacks a positive-degree monic divisor")
        qh,rh=divide(h,gcd)
        qr,rr=divide(r,gcd)
        need(not rh and not rr,"proposed gcd does not divide both inputs")
        for x in range(N):
            need(at(gcd,x)*at(qh,x)%P==at(h,x) and at(gcd,x)*at(qr,x)%P==at(r,x),
                 "independent common-factor scalar check failed")
        rec.update({"candidate_is_unit":False,"h1_quotient":qh,"candidate_quotient":qr})
    payload=json_bytes(rec)
    out.mkdir(exist_ok=False)
    (out/"receipt.json").write_bytes(payload)
    print(json.dumps({"receipt_sha256":sha(payload),"candidate_is_unit":rec["candidate_is_unit"],
                      "gcd_degree":len(gcd)-1,"euclid_steps":steps,"points":N},sort_keys=True))


if __name__=="__main__":
    main()
