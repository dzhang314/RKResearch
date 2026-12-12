#!/usr/bin/env python3
"""One repeated-good degree-eleven residue factor; only its septic type."""

import json
from hashlib import sha256
from math import comb, lcm, prod
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx, nmod_poly

P = 19
PARAM_DEG = 11
FIELD_SIZE = P**PARAM_DEG
BASE = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
PREFIX = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-"
JACOBI = BASE + "comparison-norm"
DIVIDED = PREFIX + "discriminant70-division"
SPLIT = PREFIX + "repeated-good-s1-split"
PINS = {
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm": "b0f149426965e78bd56daa3d39c60937237b21c5a8ff8a37fbe5db6c00f361c5",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-discriminant70-division": "cb62ed2663b8bd20ee1b921bac0e6fac339d4ff2f19ebf293156d3656c7b000a",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-s1-split": "cefe4c4776b272129ee0df86a0547990907ca108cc448f77006b554d065f23a8",
}
JACOBI_SOURCE = "a936c5e6a84413405bb92cb93da4ca597590d2d445654a6d62586eabf9c930ef"
DIVIDED_OUT = "5973be2514df584871ac50f40fd791e5c614be77eff3f17230c9b53ce83a750f"
DIVIDED_COEFF = "60b7dca6dae8e66b273d51c7ef19d1c3b04cc230189cdf72aad1d535477f6098"
SPLIT_OUT = "42db81e13c2a64e88492af61434f20038b7d142e5269001bddd8d131875adb2a"
H_COEFF = "c37e8f7f20682524a32ac2b129300860e52bf28e1d11c9a32d1c73cf60cb4d56"
C_COEFF = "1766c33e970d7cc0c8e43bb02acb877f2eee9cf3076751458d0446975d979325"
G_COEFF = "38d4eb5c8f887ca234c4c5b63785666bb878a8f7e21f8176e19e34b98db72e7e"
ONE = nmod_poly([1], P)


def sha(raw):
    return sha256(raw).hexdigest()


def js(x):
    return json.dumps(x, ensure_ascii=True, separators=(",", ":"))


def hs(x):
    return sha(js(x).encode("ascii"))


def coeff(q):
    return [int(q[i]) for i in range(q.degree() + 1)]


def exact(a, b):
    q, r = divmod(a, b)
    assert not r and q*b == a, ("ground quotient", coeff(r))
    return q


def ground(values, deg, digest):
    assert type(values) is list and len(values) == deg + 1 and values[-1] != 0
    assert all(type(v) is int and 0 <= v < P for v in values)
    assert hs(values) == digest
    return nmod_poly(values,P)


def only(lines, label):
    row, = [line[len(label):] for line in lines if line.startswith(label)]
    return json.loads(row)


def legendre(n):
    # Exact integer generator from the pinned comparison source.
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]


def jacobi(n):
    return [(a+b)//2 for a,b in zip(legendre(n)[1:]+[0],legendre(n+1)[1:])]


def input_polys():
    here=Path(__file__).resolve().parent
    rows=(here/"PINNED.tsv").read_text().splitlines()
    assert rows[0]=="packet\tmanifest_sha256" and len(rows)==len(PINS)+1
    assert dict(row.split("\t") for row in rows[1:])==PINS
    roots=tuple(Path(s).resolve() for s in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    folders={
        name:next(root/name for root in roots if (root/name/"SHA256SUMS").is_file()
                  and sha((root/name/"SHA256SUMS").read_bytes())==digest)
        for name,digest in PINS.items()
    }
    assert sha((folders[JACOBI]/"replay.py").read_bytes())==JACOBI_SOURCE
    j7,j6=jacobi(7),jacobi(6)
    assert (len(j7),len(j6),j7[-1],j6[-1],j7[0],j6[0])==(8,7,6435,1716,-8,7)
    body=(folders[SPLIT]/"expected.txt").read_bytes()
    raw=(folders[DIVIDED]/"expected.txt").read_bytes()
    assert sha(body)==SPLIT_OUT and sha(raw)==DIVIDED_OUT
    assert (folders[SPLIT]/"expected.stderr").read_bytes()==b""
    assert (folders[DIVIDED]/"expected.stderr").read_bytes()==b""
    ls=body.decode("ascii").splitlines()
    ordering=[json.loads(s[7:]) for s in ls if s.startswith("factor ")]
    names=["previously screened simple-good","zero-clock kept separate","repeated-good all",
           "repeated-good singleton role","repeated-good multiple roles"]
    assert [row["name"] for row in ordering]==names
    assert [(r["degree"],r["multiplicity"],r["mass"]) for r in ordering]==[
        (4788,1,4788),(1,12,12),(120,6,720),(0,6,0),(120,6,720)]
    assert ordering[0]["coefficients_sha256"]==G_COEFF and ordering[3]["coefficients"]==[1]
    assert ordering[2]["coefficients_sha256"]==H_COEFF==ordering[4]["coefficients_sha256"]
    assert ordering[2]["coefficients"]==ordering[4]["coefficients"]
    assert ordering[1]["coefficients_sha256"]==C_COEFF and ordering[1]["coefficients"]==[7,1]
    assert only(ls,"exact partition ")=={
        "retained_mass":732,"zero_clock_mass":12,"singleton_mass":0,"multiple_mass":720,
        "discarded_in_this_test":0,
        "unmodified_S1":"2385991de816c5cc7ee5dc49b4003ec28e4bff88b7edcde680405637dd26be51"
    }
    h=ground(ordering[4]["coefficients"],120,H_COEFF)
    c=ground(ordering[1]["coefficients"],1,C_COEFF)
    assert h.gcd(h.derivative())==ONE and h.gcd(c)==ONE
    raw=ground(only(raw.decode("ascii").splitlines(),"coefficients "),5520,DIVIDED_COEFF)
    assert int(raw[5520])==2 and int(raw[0])==15
    n=raw*pow(2,-1,P)
    all_retained=c**12*h**6
    g=exact(n,all_retained)
    assert g.degree()==4788 and hs(coeff(g))==G_COEFF
    return h,c,all_retained,j7,j6


def isolate(h):
    y=nmod_poly([0,1],P)
    z=pow(y,P,h)
    linear=h.gcd(z-y)
    assert linear.degree()==2 and not (h%linear)
    for _ in range(1,PARAM_DEG):
        z=pow(z,P,h)
    block=h.gcd(z-y)
    f=exact(block,linear)
    assert f.degree()==PARAM_DEG and int(f[PARAM_DEG])==1
    assert f.gcd(f.derivative())==ONE and f.gcd(linear)==ONE
    ysmall=y%f
    assert pow(ysmall,FIELD_SIZE,f)==ysmall
    assert f.gcd(pow(ysmall,P,f)-ysmall)==ONE
    other=exact(h,f)
    assert other.degree()==109 and other.gcd(f)==ONE and not (other%linear)
    return f,other


def polynomial(name,q):
    a=coeff(q)
    print("polynomial "+js({"name":name,"degree":q.degree(),"coefficients_sha256":hs(a),
                            "coefficients":a}),flush=True)


def model(f,j7,j6):
    # Construct only the parameter field itself, never a hull splitting extension.
    base=fmpz_mod_poly_ctx(P)
    E=fq_default_ctx(modulus=base(coeff(f)),var="t",fq_type="FQ_NMOD")
    S=fq_default_poly_ctx(E)
    t=E.gen()
    assert S(coeff(f))(t)==0 and FIELD_SIZE.bit_length()<=47
    X=S.gen()
    W=(S(j7)+S(j6)*t)*E(pow(6435,-1,P))
    assert W.degree()==7 and W[7]==E(1) and W[0]!=E(0)
    assert W.gcd(W.derivative())==S([1])
    lead,fac=W.factor()
    assert lead==E(1) and 1<=len(fac)<=7
    assert all(m==1 and 1<=v.degree()<=7 and v.is_monic() for v,m in fac)
    assert prod((v for v,_ in fac),start=S([lead]))==W
    assert all(g.gcd(h)==S([1]) for i,(g,_) in enumerate(fac) for h,_ in fac[i+1:])
    relative=tuple(sorted(g.degree() for g,_ in fac))
    assert sum(relative)==7 and lcm(*relative)<=12
    # Independent irreducibility check for each output factor.
    for g,_ in fac:
        d=g.degree()
        gen=X%g
        q=gen
        proper=[i for i in range(1,d) if d%i==0]
        for j in range(1,d+1):
            q=q.pow_mod(FIELD_SIZE,g)
            if j in proper:
                assert g.gcd(q-gen)==S([1])
        assert q==gen
    # Independent degree check on the whole septic, with no root enumeration.
    q=X
    frob=[]
    for j in range(1,8):
        q=q.pow_mod(FIELD_SIZE,W)
        d=W.gcd(q-X).degree()
        assert d==sum(e for e in relative if j%e==0)
        frob.append(d)

    def field_coeff(element):
        a=[int(v) for v in element.to_list()]
        assert len(a)<=PARAM_DEG and all(0<=v<P for v in a)
        return a+[0]*(PARAM_DEG-len(a))
    def poly_coeff(g):
        return [field_coeff(g[j]) for j in range(g.degree()+1)]

    values=sorted([poly_coeff(g) for g,_ in fac],key=lambda a:(len(a),a))
    w=poly_coeff(W)
    print("septic "+js({"base_degree":PARAM_DEG,"coefficients_sha256":hs(w),"coefficients":w}),flush=True)
    print("factors "+js({"relative_degrees":relative,"certified_Frobenius_gcd_degrees":frob,
                         "factors_sha256":hs(values),"factors":values,
                         "constructed_hull_splitting_extensions":0}),flush=True)
    if any(d in relative for d in (5,7)):
        raise ValueError(("orbit/multiplicity consistency diagnostic; retain all factors",relative))
    print("No role, determinant, rank, diagonal guard, or fifth condition tested.")


def main():
    assert len(argv)==1
    h,c,retained,j7,j6=input_polys()
    f,other=isolate(h)
    untouched=c**12*other**6
    assert untouched.degree()==666 and retained.degree()==732
    assert f.gcd(untouched)==ONE and f**6*untouched==retained
    polynomial("selected degree-eleven factor",f)
    polynomial("other repeated-good square-free support (both linears included)",other)
    polynomial("untested complement including separate zero-clock power",untouched)
    polynomial("complete retained support including selected power",retained)
    print("selection "+js({"selected_mass":66,"other_mass":666,
                           "full_retained_mass":732,"removed_mass":0}),flush=True)
    model(f,j7,j6)


if __name__=="__main__":
    main()
