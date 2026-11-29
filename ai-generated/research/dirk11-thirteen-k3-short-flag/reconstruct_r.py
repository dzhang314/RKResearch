"""Bounded integral-trace recovery of r, using the established D360 cofactor branch."""
from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from pathlib import Path
from time import monotonic
import sys

# The certified integer coefficients may have more than 4300 digits.
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

from flint import fmpz_mod_poly_ctx, fmpz_poly

HERE = Path(__file__).resolve().parent
old = HERE.parent / "dirk11-thirteen-k3-unramified-9049"
seed = json.loads((HERE.parent / "dirk11-thirteen-k3-clock-field" / "seed-9049.json").read_text())
coeff = list(map(int, json.loads((old / "d360.json").read_text())))
inputs = {k:list(map(int,v)) for k,v in json.loads((old/"clock-numerators.json").read_text()).items()}
t = 49898940326153745887083539334598098849623833636168814344480370
Dint = fmpz_poly(coeff)
dprime = [int(v) for v in Dint.derivative().coeffs()]
numer = {"a":inputs["a_numerator"], "p0":inputs["p0_numerator"]}
j4 = [1,-14,56,-84,42]
j5 = [-1,20,-120,300,-330,132]
p=9049
arg=ArgumentParser(description=__doc__)
arg.add_argument("exponent",type=int)
arg.add_argument("--output",type=Path)
args=arg.parse_args()
e=args.exponent
assert e>=2
start=monotonic()

zmax=Q(9,5)
Cb=360*sum(map(abs,coeff))*zmax**359
Ua=2*t**9*53088*zmax**9
Up=2*t**9*2247048*zmax**9*Ua**3
Ur=2*t**18*100834120317888*zmax**18*Ua**6*Up**7
if args.output is not None:
    assert 2*Cb*Ur<p**e,"need at least 5215 digits for certified recovery"

k=1; r=seed["roots"]["r"]; inverses={}
while k<e:
    k=min(2*k,e)
    m=p**k
    R=fmpz_mod_poly_ctx(m)
    f=R(coeff)*pow(coeff[-1],-1,m)
    z=R.gen()
    def mul(a,b):return a.mul_mod(b,f)
    def ev(cs,w):
        acc=R.zero()
        for c in reversed(cs):acc=mul(acc,w)+c
        return acc
    def inv(a,key):
        if key not in inverses:
            P=fmpz_mod_poly_ctx(p)
            inverses[key]=[int(x) for x in P([int(x)%p for x in a.coeffs()]).inverse_mod(P(seed["modulus"])).coeffs()]
        b=R(inverses[key])
        b=mul(b,2-mul(a,b))
        assert mul(a,b)==1
        inverses[key]=[int(x) for x in b.coeffs()]
        return b
    dz=R(dprime)
    q4,q5=ev(j4,z),ev(j5,z)
    raw=[mul(j5[i]*q4-(j4[i] if i<5 else 0)*q5,z.pow_mod(i,f)) for i in range(6)]
    for i in range(5,0,-1):raw[i-1]+=raw[i]
    assert not raw[0]
    Qc=raw[1:]; L=Qc[-1]
    ca=L*t**9; cp=mul(ca.pow_mod(3,f),L*(2*t**9))
    a=mul(R(numer["a"]),inv(mul(ca,dz),"a_den"))
    p0=mul(R(numer["p0"]),inv(mul(cp,dz),"p_den"))
    for j in range(4,0,-1):Qc[j-1]+=mul(a,Qc[j])
    assert not Qc[0]
    S0,S1,S2,l=Qc[1:]
    L0=mul(mul(p0,p0),S2-mul(l,p0))-mul(p0+6,S0)
    H=12*L0; ell=3*L0-mul(l,p0.pow_mod(3,f)); mu=mul(mul(p0,p0+6),S0)
    D=10*(2*p0+3)
    cm=2*mul(p0,mu)
    cl=-mul(8*p0+6,mu)-2*mul(p0,ell)+mul(p0,H)
    cq=mul(8*p0+6,ell)-mul(p0,H)
    bm=-mu; bl=ell
    fc=[mul(cm,bm-H)+mul(D,mul(bm,bm)),
        mul(cm,bl+H)+mul(cl,bm-H)-mul(D,mul(bm,bm)-2*mul(bm,bl)),
        mul(cl,bl+H)+mul(cq,bm-H)-mul(D,2*mul(bm,bl)-mul(bl,bl)),
        mul(cq,bl+H)-mul(D,mul(bl,bl))]
    fp=[i*fc[i] for i in range(1,4)]
    r0=R(r)
    inv0=inv(ev(fp,r0),"r_der")
    r0=r0-mul(ev(fc,r0),inv0)
    assert ev(fc,r0)==0
    inv(ev(fp,r0),"r_der")
    r=[int(x) for x in r0.coeffs()]
    print(f"r root verified through {k} digits after {monotonic()-start:.2f}s",flush=True)

if args.output is not None:
    # The denominators of a and p0 used in this integral scaling are
    # their leading-coefficient factors ca, cp, without the D' factors.
    weight=mul(mul(ca.pow_mod(6,f),cp.pow_mod(7,f)),fc[3])*t**18
    numer_r=mul(mul(weight,r0),dz)
    centered=[int(numer_r[i]) if 2*int(numer_r[i])<m else int(numer_r[i])-m for i in range(360)]
    assert max(map(abs,centered))<=Cb*Ur
    args.output.write_text(json.dumps([str(v) for v in centered],separators=(",",":"))+"\n")
    print("Recovered integral trace numerator for r, maximum coefficient bits",max(abs(v).bit_length() for v in centered))
