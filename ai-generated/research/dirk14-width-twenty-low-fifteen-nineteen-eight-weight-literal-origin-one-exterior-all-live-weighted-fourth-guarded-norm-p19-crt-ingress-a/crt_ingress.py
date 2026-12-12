#!/usr/bin/env python3
"""Unrun CRT ingress only: clock coordinates and exact monic role-quartic division."""

import ast
import json
from hashlib import sha256
from math import comb
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import nmod_poly

P=19
D=4788
N=6360
ONE=nmod_poly([1],P)
ZERO=nmod_poly([0],P)
T=nmod_poly([0,1],P)
BANK="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-weighted-coordinate-reconstruction-receipt"
NORM="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division"
JAC="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm"
PINS={
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm": "b0f149426965e78bd56daa3d39c60937237b21c5a8ff8a37fbe5db6c00f361c5",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division": "df0e84da9c6a6e03b70341f1a458eb0796fc92d81b97ef5201a1cbb7bfcd4485",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-weighted-coordinate-reconstruction-receipt": "7f5958a47b1e738ebd9bd252e3f403ca41137a2f9219e999b2831ce65541ea37"
}
COEFFICIENTS=["2385991de816c5cc7ee5dc49b4003ec28e4bff88b7edcde680405637dd26be51","5a81d357a904194c1c0db1b20ba36fbcc83229d84881f74a7096ac0b3f631a2c","92a96bd632140aad0951f67d90b70e80d6428bf0eb4dbb1930d6cc282d1060ee","0da2048439625aea4ecafb0226f5a234ee3c9cf5d5b37087ed7015fb180428c3","4f305e53aa7c00191207a6ff234fa84427bf981e25b46d9d5610cf2bdec6ef22"]
BANK_DIGEST="06f8352b07688ee27507f257d64ddd3b0ba7fcf47aace3d2d362ca1231436c68"
BANK_STDOUT="109a67ac2a69bcfc9d377902f9a2d0800a132f972347d324cd69e9accc80315f"
NORM_STDOUT="6fa4f99abf84b3d2e4361b283dbb3f90f01560215abb8dfba24e65e97b67667a"
NORM_COEFF="823ab35700a7576bcf06a1a592d205d6461345856f8017750a0bd45d87059628"
NORM_MONIC="77e706520a93a229a267d4202301bf811c579db7e86633954220388251fc9e9d"
JAC_SOURCE="a936c5e6a84413405bb92cb93da4ca597590d2d445654a6d62586eabf9c930ef"
WEIGHTS=("S1","Sr","Su","Ssum","Sprod")


def sha(b):
    return sha256(b).hexdigest()


def jtext(o):
    return json.dumps(o,ensure_ascii=True,separators=(",",":"))


def hs(o):
    return sha(jtext(o).encode("ascii"))


def coeff(p):
    return [int(p[i]) for i in range(p.degree()+1)]


def get_line(lines,prefix):
    s,=[row[len(prefix):] for row in lines if row.startswith(prefix)]
    return json.loads(s)


def checked_inputs():
    here=Path(__file__).resolve().parent
    rows=(here/"PINNED.tsv").read_text().splitlines()
    assert len(rows)==4 and rows[0]=="packet\tmanifest_sha256"
    assert dict(line.split("\t") for line in rows[1:])==PINS
    roots=tuple(Path(s).resolve() for s in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    dirs={name:next(root/name for root in roots
                    if (root/name/"SHA256SUMS").is_file()
                    and sha((root/name/"SHA256SUMS").read_bytes())==want)
          for name,want in PINS.items()}
    bank=dirs[BANK]
    names=("stdout-head.txt",*(w+".stdout" for w in WEIGHTS),"stdout-tail.txt")
    exact=b"".join((bank/name).read_bytes() for name in names)
    assert len(exact)==80248 and sha(exact)==BANK_STDOUT and (bank/"expected.stderr").read_bytes()==b""
    lines=exact.decode("ascii").splitlines()
    assert len(lines)==10 and lines[-2:]==[
        "All five dual transforms and pointwise coefficient re-evaluations passed.",
        "No CRT, unit inverse, projective K screen or residue exclusion performed.",
    ]
    meta=get_line(lines,"weighted bank ")
    assert meta==json.loads((bank/"BANK.json").read_bytes())
    assert meta["weights"]==list(WEIGHTS) and meta["degrees"]==[N]*5
    assert meta["coefficient_sha256"]==COEFFICIENTS and meta["bank_sha256"]==BANK_DIGEST
    assert meta["evaluation_manifest_sha256"]=="0c61cd5723809d8fd087c5d0697892b02d7cdb8cf74bdbeac20ba5cb35a26fe4"
    assert meta["reconstruction_manifest_sha256"]=="bb1a6cb31864d5ba02291ae34c174571121cd7434a5301b6343e446a8094e744"
    assert meta["dual_ledger_sha256"]=="964930126c8a12665a4481b801800243c0f261350599b9b750ed4218c409ea3b"
    ps=[]
    for i,line in enumerate(lines[3:8]):
        assert line.startswith("polynomial ")
        row=json.loads(line[11:])
        assert set(row)=={"name","degree","coefficients"} and row["name"]==WEIGHTS[i]
        assert line=="polynomial "+jtext(row)
        c=row["coefficients"]
        assert row["degree"]==N and len(c)==N+1 and c[-1]!=0
        assert all(type(z) is int and 0<=z<P for z in c)
        assert hs(c)==COEFFICIENTS[i]
        ps.append(row)
    assert hs(ps)==BANK_DIGEST
    st=(dirs[NORM]/"expected.txt").read_bytes()
    assert sha(st)==NORM_STDOUT and (dirs[NORM]/"expected.stderr").read_bytes()==b""
    ls=st.decode("ascii").splitlines()
    nc=get_line(ls,"coefficients ")
    assert get_line(ls,"exact quotient ")=={
        "degree":N,"leader":18,"constant":10,"sha256":NORM_COEFF,"monic_sha256":NORM_MONIC,
    }
    assert len(nc)==N+1 and nc[-1]==18 and nc[0]==10 and hs(nc)==NORM_COEFF
    assert all(type(z) is int and 0<=z<P for z in nc)
    nm=[z*pow(nc[-1],-1,P)%P for z in nc]
    assert hs(nm)==NORM_MONIC and nm[-1]==1
    c0,disc=get_line(ls,"C0 coefficients "),get_line(ls,"monic-hull discriminant coefficients ")
    assert c0==[5,17] and disc==[7,10,5,4,17,3,0,0,17,3,2,4,6]
    body=(dirs[JAC]/"replay.py").read_bytes()
    assert sha(body)==JAC_SOURCE
    selected=[f for f in ast.parse(body).body if isinstance(f,ast.FunctionDef)
              and f.name in ("legendre","jacobi")]
    assert [f.name for f in selected]==["legendre","jacobi"]
    space={"comb":comb}
    exec(compile(ast.Module(body=selected,type_ignores=[]),str(dirs[JAC]/"replay.py"),"exec"),space)
    j7,j6=space["jacobi"](7),space["jacobi"](6)
    assert (len(j7),len(j6),j7[-1],j6[-1],j7[0],j6[0])==(8,7,6435,1716,-8,7)
    return nmod_poly(nm,P),nmod_poly(c0,P),nmod_poly(disc,P),[nmod_poly(q["coefficients"],P) for q in ps],j7,j6


def division(x,y):
    a,b=divmod(x,y)
    assert not b
    return a


def stop(which, *, g=None, extra=None):
    out={"step":which}
    if g is not None:
        out.update(component_degree=g.degree(),component_coefficients=coeff(g))
    if extra is not None:
        out["data"]=extra
    print("CRT ingress diagnostic "+jtext(out),flush=True)
    raise AssertionError(which)


def require(which,condition,components=None):
    if not condition:
        stop(which,extra=components)


def simple_good(f,c0,disc):
    repeated=f.gcd(f.derivative())
    w=division(f,repeated)
    simple=division(w,w.gcd(repeated))
    bad=simple.gcd(c0*disc)
    G=division(simple,bad)
    other=division(f,G)
    require("exact simple-good selection",G.degree()==D and G.leading_coefficient()==1
            and f==G*other and other.degree()==N-D and G.gcd(other)==ONE
            and G.gcd(f.derivative())==ONE and G.gcd(G.derivative())==ONE
            and G.gcd(c0*disc)==ONE,
            {"simple_good":G.degree(),"other":other.degree()})
    return G,other


def inv_checked(x,G,label):
    g,s,y=x.xgcd(G)
    if g.degree()!=0:
        stop(label,g=g)
    k=int(g[0])
    assert k!=0
    c=pow(k,-1,P)
    assert (s*x+y*G)*c==ONE
    out=(s*c)%G
    assert out*x%G==ONE
    return out


def must_unit(x,G,label):
    g=G.gcd(x)
    if g!=ONE:
        stop(label,g=g)


def xpoly_mult(a,b,G):
    vals=[ZERO]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            vals[i+j]=(vals[i+j]+x*y)%G
    return vals


def monic_div(a,b,G):
    assert len(a)>=len(b)>=2 and b[-1]==ONE
    rest=a[:]
    deg=len(b)-1
    out=[ZERO]*(len(a)-deg)
    for k in range(len(out)-1,-1,-1):
        q=rest[deg+k]
        out[k]=q
        for j,c in enumerate(b):
            rest[j+k]=(rest[j+k]-c*q)%G
        assert rest[deg+k]==ZERO
    return out,rest[:deg]


def eval_a(poly,x,G):
    s=ZERO
    for a in reversed(poly):
        s=(s*x+a)%G
    return s


def quad_remainder(poly,sig,pi,G):
    # Independent Horner with Y^2=sig*Y-pi in the free quadratic algebra.
    a,b=ZERO,ZERO
    for d in reversed(poly):
        a,b=(d-b*pi)%G,(a+b*sig)%G
    return a,b


def main():
    n,c0,disc,S,j7,j6=checked_inputs()
    G,other=simple_good(n,c0,disc)
    print("CRT ingress modulus "+jtext({
        "degree":G.degree(),"sha256":hs(coeff(G)),"retained_complement_degree":other.degree(),
        "retained_complement_sha256":hs(coeff(other)),
    }),flush=True)
    A=[p%G for p in S]
    S1inv=inv_checked(A[0],G,"S1 is not a unit; do not drop components")
    r,u,sig,pi=[(v*S1inv)%G for v in A[1:]]
    require("recover all four coordinates",all((w*A[0]-v)%G==ZERO
                for w,v in zip((r,u,sig,pi),A[1:])))
    delta=(sig*sig-4*pi)%G
    at_r=(r*r-sig*r+pi)%G
    at_u=(u*u-sig*u+pi)%G
    units=(("r",r),("u",u),("r-u",(r-u)%G),("ab",pi),("pair discriminant",delta),
           ("quadratic at r",at_r),("quadratic at u",at_u))
    for label,v in units:
        must_unit(v,G,label+" not a unit; do not drop components")

    lam=pow(j7[-1],-1,P)
    W=[((nmod_poly([j7[i],j6[i]],P))*lam)%G for i in range(7)]+[ONE]
    require("monic hull constant normalization",W[0]==-c0)
    require("r is a genuine hull root",eval_a(W,r,G)==ZERO)
    require("u is a genuine hull root",eval_a(W,u,G)==ZERO)
    q=[pi,(-sig)%G,ONE]
    require("the genuine quadratic root equation",quad_remainder(W,sig,pi,G)==(ZERO,ZERO))
    # The product is validated two ways before division; no specialization
    # at a nonunit of the quotient ring.
    P4=xpoly_mult(xpoly_mult([(-r)%G,ONE],[(-u)%G,ONE],G),q,G)
    t=(r+u)%G; v=(r*u)%G
    check=[(v*pi)%G,(-v*sig-t*pi)%G,(v+t*sig+pi)%G,(-t-sig)%G,ONE]
    require("quartic product coordinates",P4==check)
    Q3,rem=monic_div(W,P4,G)
    require("exact role quartic divisor",all(a==ZERO for a in rem),
            {"remainder_coefficient_hashes":[hs(coeff(v)) for v in rem]})
    require("monic complementary cubic",len(Q3)==4 and Q3[-1]==ONE and xpoly_mult(P4,Q3,G)==W)
    must_unit(Q3[0],G,"complementary cubic constant not a unit; do not drop components")
    data=[{"name":name,"degree":p.degree(),"coefficients":coeff(p)}
          for name,p in zip(("G","r","u","sigma","pi"),(G,r,u,sig,pi))]
    print("exact phase-A bank "+jtext({
        "weighted_bank_sha256":BANK_DIGEST,"simple_good_degree":G.degree(),
        "retained_complement_degree":other.degree(),"retained_complement_sha256":hs(coeff(other)),
        "equations":["r-root","u-root","quadratic-root","monic-role-quartic","monic-complement"],
        "unit_tests":["S1",*(name for name,v in units),"complementary cubic constant"],
        "quartic_coefficient_sha256":[hs(coeff(p)) for p in P4],
        "complement_coefficient_sha256":[hs(coeff(p)) for p in Q3],
        "coordinate_sha256":[hs(p["coefficients"]) for p in data],
        "phase_A_sha256":hs(data),
    }))
    for row in data:
        print("coordinate "+jtext(row),flush=True)
    print("All clock equalities and unit tests checked over the full simple-good modulus.")
    print("Repeated-good and clock-bad complement retained. No M, F, K, rank or exclusion run.")


if __name__=="__main__":
    assert argv[1:]==[]
    main()
