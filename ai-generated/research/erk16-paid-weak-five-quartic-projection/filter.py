#!/usr/bin/env python3
"""Reconstruct three exact quotient filters from the pinned cofactor tape."""
from hashlib import sha256
from pathlib import Path

from flint import fmpz_poly

A=Path(__file__).resolve().parent.parent
SOURCE=A/"erk16-weak-five-quartic-split-projective"/"replay_filter.py"
PAID=(2,3,5,7,11,13)

def strip_pay(n):
    assert n>0
    for p in PAID:
        while n%p==0:
            n//=p
    return n

def quotients():
    scope={"fmpz_poly":fmpz_poly}
    original=SOURCE.read_bytes()
    assert sha256(original).hexdigest()=="356682982c3c06dab45145285571d4969aa3623d4cdb9865645e9e68522275a4"
    aa=original.decode("utf-8").split('mats, paid103 = build()')[0]
    replacements=(
        ("    normalized = []","    normalized = []; scales=[]"),
        ("        assert content > 0",
         "        assert content > 0\n        scales.append((scale,content))"),
        ("for exponent in (2,3,5):","for exponent in (2,3,5,7):"),
        ("    return mats,paid103","    return mats,paid103,scales"),
        ("int(ET.dup_resultant(A[m:], B[n:], ZZ))",
         "int(fmpz_poly(A[m:][::-1]).resultant(fmpz_poly(B[n:][::-1])))"),
    )
    for old,new in replacements:
        assert aa.count(old)==1
        aa=aa.replace(old,new)
    exec(aa,scope)
    mats,_,scales=scope["build"]()
    assert len(scales)==20
    assert all(strip_pay(a)==strip_pay(b)==1 for a,b in scales)
    print("all 20 minor scales and contents are 16!-paid",flush=True)
    B=scope["B"]
    sample=scope["sample"]
    n=scope["BOUND"]
    good_hashes=(
        "7b9a3589e60b5af7af90f7a4f8e1069ffb1acd42105209786718e20874bb28e4",
        "098b801a8631373bbc7ca06fb3c70649521e34aca9ffce22863d09eabac83be7",
        "43516605f6b37a8c573cda5f9d55f598cb7b7913bc1c5ec4308bf8b80c8b8b6a",
    )
    out=[]
    for j,h in enumerate(good_hashes,1):
        case=[mats[0],mats[j],mats[j]]
        vals=[sample(case,a)[0] for a in range(n+1)]
        f=scope["interpolate"](vals)
        assert f.degree()==630
        assert all(f.eval(a)==sample(case,a)[0] for a in (-1,n+1))
        q,r=scope["s"].div(f,B)
        assert r.is_zero and q.degree()==531
        q=q.set_domain(scope["ZZ"])
        assert scope["digest"](q)==h
        out.append([int(a) for a in reversed(q.all_coeffs())])
        print("exact degree 630 / 531 quotient",j,"SHA256",h,flush=True)
    return out
