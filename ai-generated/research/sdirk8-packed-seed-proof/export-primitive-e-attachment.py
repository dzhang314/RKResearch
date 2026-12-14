#!/usr/bin/env python3
"""Generate only the SDIRK8 F0*U0=P*Q_E+k*E0 attachment observation.

Use pinned DATA.lean C_DATA.lean TERMINAL_DATA.lean. No network or writes;
generated Lean literals are untracked. --gate 0..4, --negative and
--complete emit replay modules. --summary records exact offline arithmetic.
"""
import argparse
from hashlib import sha256
import json
import math
from pathlib import Path
import sys

from flint import fmpz_poly as Z

TERMINAL_SCRIPT = "fa33554ef0df172bf080b63d0b8d7ef2c4f431ac1fe798bfb0304e3ffd07b09c"
TERMINAL_DATA = "78b097ff0f1df882d7a9c86a395bc870540dc34335b4af2252c5f7ff664d6747"
Q_E_PIN = "21747656b5902bf7874273762c8de0babbf210252779e892ecbcc7beb17687a1"
LO = (-27,-16,-5,6,17)
NS = "RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveEAttachment"

if not __debug__:
    raise RuntimeError("do not use Python -O")
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

def sha(raw):
    return sha256(raw).hexdigest()

def inputs(path, pin):
    raw = path.read_bytes()
    assert sha(raw) == pin
    d = {"__name__":"_pinned_sdirk8_attachment_import", "__file__":str(path)}
    exec(compile(raw, str(path), "exec"), d)
    return d

def make(data,c_data,t_data,terminal):
    # Reuse the earlier byte-pinned producer's raw legacy product and C checks.
    T = inputs(terminal, TERMINAL_SCRIPT)
    cpath = terminal.with_name("export-primitive-c.py")
    apath = terminal.with_name("export-primitive-centered-arms.py")
    e0, qt, tau0, legacy = T["make"](data,c_data,cpath,apath)
    traw = t_data.read_bytes()
    assert sha(traw) == TERMINAL_DATA and traw == T["data_lean"](e0,qt,tau0)
    A = T["import_exact"](apath,T["ARM_PIN"])
    C = T["import_exact"](cpath,T["C_EXPORT_PIN"])
    norm, split, seed = (A[n] for n in ("norm","split","seed"))
    fp, mag = C["fingerprint"], C["magnitude"]
    P,D,_ = A["inputs"](data)
    txt = data.read_text()
    da,a = seed(txt,"aSeed")
    dm,m = seed(txt,"mSeed")
    Dl,ld = seed(txt,"lambdaSeed")
    Du,u0 = seed(txt,"groupInverse")
    assert D == math.lcm(13,da,dm) and math.gcd(Du,*(int(x) for x in u0)) == 1
    assert split(u0) == (1,u0) and Du > 0 and u0.degree() == 27
    ad,md,z = (D//da)*a,(D//dm)*m,Z([0,D//13])
    one,zero = Z([1]),Z([])
    mul = lambda p,q: p*q%P
    vs = [t**2%P for t in (2*D-z,8*D-z,14*D-z,2*ad-z,2*md-z)]

    # Different producer from the terminal packet: one centered polynomial,
    # then synthetic quotients at the five squared roots.
    cf = [one]
    for v in vs:
        cf = [(-v*cf[0])%P]+[(r-v*s)%P for r,s in zip(cf,cf[1:])]+[cf[-1]]
    assert len(cf) == 6 and cf[-1] == one
    Q = []
    for v in vs:
        b = [zero]*4+[one]
        for j in range(3,-1,-1):
            b[j] = (cf[j+1]+v*b[j+1])%P
        assert (cf[0]+v*b[0])%P == zero
        S = sum((k*mul(p,z**(2*j)) for j,(k,p) in enumerate(zip((315,105,63,45,35),b))),zero)
        Q.append(Dl*S+80640*D**8*ld)
    ell = 17*ad-54*D
    delta = -54*mul(mul(ad-D,ad-4*D),ad-7*D)
    program = [["mul",i,j] for i,j in ((0,1),(7,5),(2,3),(9,6),(8,10),(11,4))]
    leaves = list(map(split,Q+[ell,delta]))
    _,costs,(gf,f0) = A["block"](P,program,leaves)
    assert gf>0 and split(f0) == (1,f0) and f0.degree() == 27

    # No inversion, arbitrary lift, or nonzero-at-root hypothesis here.
    k,ec = split(mul(f0,u0))
    assert ec == e0 and k>0 and sha(mag(gf*k)) == legacy["E_content"]
    quotient,r = divmod(f0*u0-k*e0,P)
    assert not r and fp(quotient) == Q_E_PIN
    assert f0*u0 == P*quotient+k*e0 and quotient.degree() == 26

    blocks = []
    for lo in LO:
        reads = [0]*5
        peak = 0
        for x in range(lo,lo+11):
            obs = [T["int_horner"](p,x) for p in (f0,u0,P,quotient,e0)]
            reads = [max(a,b[1]) for a,b in zip(reads,obs)]
            f,u,p,q,e = (b[0] for b in obs)
            a,b,c = f*u,k*e,p*q
            assert a-b == c
            peak = max(peak, *(abs(b).bit_length() for b in (a,b,c,a-b)))
        blocks.append(dict(lo=lo,hi=lo+10,horner_peak_bits=reads,max_integer_bits=peak))
    assert max(b["max_integer_bits"] for b in blocks) == 15046
    assert e0[0] != 0 and f0[0]*u0[0]-(k+1)*e0[0] != P[0]*quotient[0]
    summary = dict(
        C0=legacy["C0"], E0=fp(e0), F0=fp(f0), U0=fp(u0), Q_E=fp(quotient),
        k=sha(mag(k)), Du=sha(mag(Du)), F_content=sha(mag(gf)),
        E_content=legacy["E_content"],
        bits=dict(F0_l1=norm(f0).bit_length(),U0_l1=norm(u0).bit_length(),
                  Q_E_l1=norm(quotient).bit_length(),k=k.bit_length(),Du=Du.bit_length(),
                  F_content=gf.bit_length()),
        degrees=[f0.degree(),u0.degree(),P.degree(),quotient.degree(),e0.degree()],
        grid=blocks, wrong_scale_rejected_at_zero=True,
        F_future_packed_cost_bits=[r["cost_bits"] for r in costs])
    return f0,u0,Du,quotient,k,summary

def data_lean(f0,u0,Du,q,k):
    def ls(p,n):
        return "[\n  "+",\n  ".join(str(int(p[i])) for i in range(n))+"\n]"
    return f"""module

public import RKCert.ReviewedNative.IntegerPolyRootReplay

@[expose] public section

/-! Primitive attachment data. Neither F0 factor readout nor inversion is asserted. -/
namespace {NS}.Data
open IntegerPolyRootReplay

def f0 : ZP := {ls(f0,28)}

def u0 : ZP := {ls(u0,28)}

def uDen : Nat := {Du}

def quotient : ZP := {ls(q,27)}

def k : Int := {k}

end {NS}.Data
""".encode("utf-8")

def node(lo):
    a = f"({lo})" if lo<0 else str(lo)
    return f"((List.range 11).map (fun j => {a}+(Int.ofNat j)))"

def gate(i=None):
    neg=i is None
    name="wrong_scale_rejected" if neg else f"block_{i}_checked"
    scale="(Data.k+1)" if neg else "Data.k"
    nodes="[0]" if neg else node(LO[i])
    ans="false" if neg else "true"
    return f"""module

public import RKCert.ReviewedNative.IntegerPolyScaledGridObservation
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessData
public import RKCert.ReviewedNative.SDIRK8PrimitiveTerminalData
public import RKCert.ReviewedNative.SDIRK8PrimitiveEAttachmentData

public section
namespace {NS}
open IntegerPolyRootReplay IntegerPolyRootReplay.GridObservation

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem {name} :
    checkScaled Data.f0 Data.u0 P Data.quotient PrimitiveCTerminal.Data.e0 {scale}
      {nodes} = {ans} := by
  decide +kernel

end {NS}
""".encode("utf-8")

def complete():
    imports="".join(f"public import EAttachGate{i}\n" for i in range(5))
    blocks=" ++\n  ".join(map(node,LO))
    return f"""module

{imports}
public section
namespace {NS}
open IntegerPolyRootReplay IntegerPolyRootReplay.GridObservation
open IntegerPolyRootReplay.RationalResidue (qEval fractions eval_fractions)

private def grid : List Int :=
  {blocks}

private theorem grid_nodup : grid.Nodup := by decide +kernel

private theorem grid_budget :
    budget Data.f0 Data.u0 P Data.quotient PrimitiveCTerminal.Data.e0 ≤ grid.length :=
  by decide +kernel

/-- Primitive polynomial identity, independent of the normalization of F. -/
theorem attachment_read_checked {{K : Type*}} [CommRing K] {{x : K}} (root : eval P x = 0) :
    eval Data.f0 x * eval Data.u0 x = (Data.k : K) * eval PrimitiveCTerminal.Data.e0 x := by
  apply eval_scaled_product_at_root root grid_nodup grid_budget
  simp only [grid, checkScaled_append, block_0_checked, block_1_checked,
    block_2_checked, block_3_checked, block_4_checked]
  rfl

/-- U0 is the actual signed numerator list of the existing stored rational seed. -/
theorem eval_groupInverse_seed {{K : Type*}} [Field K] [CharZero K] (x : K) :
    qEval groupInverse x = eval Data.u0 x / (Data.uDen : K) := by
  change qEval (fractions Data.uDen Data.u0) x = _
  exact eval_fractions Data.uDen Data.u0

end {NS}
""".encode("utf-8")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("data",type=Path)
    p.add_argument("c_data",type=Path)
    p.add_argument("terminal_data",type=Path)
    p.add_argument("--terminal-core",type=Path,default=Path(__file__).with_name("export-primitive-terminal-grid.py"))
    out=p.add_mutually_exclusive_group()
    out.add_argument("--summary",action="store_true")
    out.add_argument("--gate",type=int,choices=range(5))
    out.add_argument("--negative",action="store_true")
    out.add_argument("--complete",action="store_true")
    a=p.parse_args()
    if a.gate is not None:
        s=gate(a.gate)
    elif a.negative:
        s=gate()
    elif a.complete:
        s=complete()
    else:
        *d,s=make(a.data,a.c_data,a.terminal_data,a.terminal_core)
        s=(json.dumps(s,indent=2,sort_keys=True)+"\n").encode("ascii") if a.summary else data_lean(*d)
    sys.stdout.buffer.write(s)

if __name__ == "__main__":
    main()
