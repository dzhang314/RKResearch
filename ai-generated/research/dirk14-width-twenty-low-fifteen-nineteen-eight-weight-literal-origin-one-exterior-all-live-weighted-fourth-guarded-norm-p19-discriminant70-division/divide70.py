#!/usr/bin/env python3
"""Unrun arithmetic check of the analytically earned discriminant^70 factor."""

import json
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import nmod_poly

P=19
POWER=70
INPUT_DEGREE=6360
OUTPUT_DEGREE=5520
NORM="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division"
CENSUS="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-residue-degree-census"
SCREEN="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-crt-phase-b-screen-receipt"
PINS={
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-crt-phase-b-screen-receipt": "b7b8a23701a41df5f2b7fb20acbbdd184f542310ce55045830d2917225091e14",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-residue-degree-census": "5a443fa4f41f68314910e7464bd6e2c6d12e2950afb4ee4764c165cf5598112a",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division": "df0e84da9c6a6e03b70341f1a458eb0796fc92d81b97ef5201a1cbb7bfcd4485",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight": "b680a708842d4b69bc318cc3ee53c4a0b324ded71c5328eb453ec55418376beb"
}
NORM_OUT="6fa4f99abf84b3d2e4361b283dbb3f90f01560215abb8dfba24e65e97b67667a"
CENSUS_OUT="82c60d09e2e2f18d92e34c8855f8aa53b13a45a8ee3289a9024c8b9532ded619"
SCREEN_OUT="bc899997729f98c2a7f87e612cc39d03652d90eaf05154fa043ca91f6de79c7a"
NORM_COEFF="823ab35700a7576bcf06a1a592d205d6461345856f8017750a0bd45d87059628"


def sha(b):
    return sha256(b).hexdigest()


def js(x):
    return json.dumps(x,ensure_ascii=True,separators=(",",":"))


def hs(o):
    return sha(js(o).encode("ascii"))


def coeff(p):
    return [int(p[i]) for i in range(p.degree()+1)]


def lookup(lines,prefix):
    s,=[row[len(prefix):] for row in lines if row.startswith(prefix)]
    return json.loads(s)


def checked_inputs():
    own=Path(__file__).resolve().parent
    pin=(own/"PINNED.tsv").read_text().splitlines()
    assert pin[0]=="packet\tmanifest_sha256" and len(pin)==len(PINS)+1
    assert dict(row.split("\t") for row in pin[1:])==PINS
    roots=tuple(Path(p).resolve() for p in
                environ.get("RK_M5_INPUT_ROOTS",str(own.parent)).split(pathsep))
    dirs={name:next(root/name for root in roots if (root/name/"SHA256SUMS").is_file()
                        and sha((root/name/"SHA256SUMS").read_bytes())==v) for name,v in PINS.items()}
    n=(dirs[NORM]/"expected.txt").read_bytes()
    v=(dirs[CENSUS]/"expected.txt").read_bytes()
    s=(dirs[SCREEN]/"expected.txt").read_bytes()
    assert sha(n)==NORM_OUT and sha(v)==CENSUS_OUT and sha(s)==SCREEN_OUT
    assert all((dirs[d]/"expected.stderr").read_bytes()==b"" for d in (NORM,CENSUS,SCREEN))
    lines=n.decode("ascii").splitlines()
    raw=lookup(lines,"coefficients ")
    assert len(raw)==INPUT_DEGREE+1 and raw[-1]==18 and raw[0]==10
    assert all(type(t) is int and 0<=t<P for t in raw) and hs(raw)==NORM_COEFF
    meta=lookup(lines,"exact quotient ")
    assert meta["degree"]==INPUT_DEGREE and meta["sha256"]==NORM_COEFF and meta["leader"]==18
    c0=lookup(lines,"C0 coefficients ")
    disc=lookup(lines,"monic-hull discriminant coefficients ")
    assert c0==[5,17] and disc==[7,10,5,4,17,3,0,0,17,3,2,4,6]
    ls=v.decode("ascii").splitlines()
    blocks=[json.loads(line[14:]) for line in ls if line.startswith("degree census ")]
    assert [b for b in blocks if b[0]=="coalescent-only"]==[
        ["coalescent-only",70,2,1],["coalescent-only",70,10,1]]
    assert [b for b in blocks if b[0]=="zero-clock-only"]==[["zero-clock-only",12,1,1]]
    assert not any(b[0]=="zero-and-coalescent" for b in blocks)
    assert lookup(ls,"Multiplicity-weighted degrees ")=={
        "simple-good":4788,"repeated-good":720,"clock-bad":852}
    earlier=lookup(s.decode("ascii").splitlines(),"simple-good survivor ")
    assert earlier["coefficients"]==[1] and earlier["eliminated_degree"]==4788
    assert earlier["untouched_complement_degree"]==1572
    return raw,c0,disc


def small_division(a,b):
    # Divide the literal coefficient array by the actual nonmonic disc.
    # Never normalize an individual factor in this path.
    assert b[-1]!=0 and len(a)>=len(b)
    inv=pow(b[-1],-1,P)
    d=len(b)-1
    w=a[:]
    q=[0]*(len(a)-d)
    for i in range(len(q)-1,-1,-1):
        x=w[i+d]*inv%P
        q[i]=x
        for j,y in enumerate(b):
            w[i+j]=(w[i+j]-x*y)%P
        assert w[i+d]==0
    return q,w[:d]


def main(direct):
    raw,c0,dc=checked_inputs()
    N=nmod_poly(raw,P);C=nmod_poly(c0,P);D=nmod_poly(dc,P)
    assert D.degree()==12 and int(D[12])==6 and D.gcd(D.derivative()).degree()==0
    assert C.degree()==1 and C.gcd(D).degree()==0
    power=D**POWER
    assert power.degree()==840 and int(power[840])==pow(6,POWER,P)
    if direct:
        after=raw
        for i in range(POWER):
            after,remainder=small_division(after,dc)
            if any(remainder):
                raise ValueError(("nonzero exact division remainder",i,remainder))
        Q=nmod_poly(after,P)
    else:
        Q,b=divmod(N,power)
        if b:
            raise ValueError(("nonzero exact division remainder",coeff(b)))
    assert Q.degree()==OUTPUT_DEGREE and Q*power==N
    assert int(Q[OUTPUT_DEGREE])*int(power[840])%P==18
    # Check full removal of the previously counted coalescent support,
    # not just a degree decrease, and preserve the separate zero place.
    assert Q.gcd(D).degree()==0
    untouched=Q.gcd(C**13)
    assert untouched.degree()==12 and untouched==N.gcd(C**13)
    values=coeff(Q)
    print("analytic discriminant-power divisor "+js(
        {"power":POWER,"degree":840,"leader":int(power[840]),"coefficients_sha256":hs(coeff(power))}))
    print("exact remaining norm "+js(
        {"degree":OUTPUT_DEGREE,"leader":values[-1],"constant":values[0],
         "coefficients_sha256":hs(values),"coalescent_gcd_degree":0,
         "unchanged_zero_clock_multiplicity":untouched.degree()}))
    print("coefficients "+js(values))
    print("Exact structural recombination; no roots, roles, fifth companion, or new field scanned.")
    print("No zero-clock, guard-zero, or unrestricted stage-bound claim from this division.")


if __name__=="__main__":
    assert argv[1:] in ([],["direct"])
    main(bool(argv[1:]))
