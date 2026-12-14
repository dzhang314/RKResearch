#!/usr/bin/env python3
"""Bound and cross-check the small actual F0 factor circuit; emits no large literals."""
import argparse
from hashlib import sha256
import json
import math
from pathlib import Path
import re
import sys

CENTERED = "6f00ac2b3631a1a90ecd847fea8e86e455e76d9e32f83125657eb826c3ecb06f"
ARMS = "c4fd4b46ad7a15cf2bb9dcb94d4dd315dcb05516a5410fb6f9aa86d34d40afe2"
C_ARM = "d600685ff5d574f72af704511451037a591da298a8287eb630d2fe15e9c4072f"
ATTACHMENT = "25fd3ae88e64e61ce354e6b3bb4675e6d4333a8427ceb1026ad4616e6e63bd29"

if not __debug__:
    raise RuntimeError("do not use Python -O")
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

def sha(raw):
    return sha256(raw).hexdigest()

def load(path, pin):
    raw = path.read_bytes()
    if sha(raw) != pin:
        raise RuntimeError(f"unexpected SHA-256 for {path.name}")
    scope = {"__file__": str(path), "__name__": "_pinned_sd8_f"}
    exec(compile(raw, str(path), "exec"), scope)
    return scope

def centered(packet):
    return load(packet/"export-centered-moments.py", CENTERED)

def make(data, cdata, tdata, packet):
    # These four older producers are independently authenticated.
    result, q4, others = centered(packet)["make"](data, cdata, tdata, packet)
    A = load(packet/"export-primitive-centered-arms.py", ARMS)
    C = load(packet/"export-primitive-c.py", C_ARM)
    Att = load(packet/"export-primitive-e-attachment.py", ATTACHMENT)
    split, norm, pack = (A[n] for n in ("split", "norm", "pack"))
    fp, mag = C["fingerprint"], C["magnitude"]
    P, D, _ = A["inputs"](data)
    assert D % 13 == 0
    d = D//13
    txt = data.read_text()
    da, ap = A["seed"](txt, "aSeed")
    Dl, _ = A["seed"](txt, "lambdaSeed")
    ad = (D//da)*ap

    # The old observations give local contents and residues of Q_i/d^8.
    factors = [(loc, residue) for _, residue, loc in others[0]]
    factors.append((q4[1], q4[3]))
    assert len(factors) == 5
    ell = split(17*ad-54*D)
    sx, xp = split(ad-4*D)
    cubic, linear = -54*sx**3, 486*D**2*sx
    db = math.gcd(cubic, linear)
    dcubic, dlinear = cubic//db, linear//db
    assert db > 0 and (db*dcubic, db*dlinear) == (cubic, linear)
    raw = dcubic*xp**3+dlinear*xp
    dq, dr0 = divmod(raw, P)
    dk, dr = split(dr0)
    delta = db*dk, dr
    assert raw == P*dq+dk*dr and dq.degree() <= 3*xp.degree()-P.degree()
    assert delta[0]*dr == -54*(ad-D)*(ad-4*D)*(ad-7*D)%P
    observation = result["delta"]["observe"]
    w = observation["w"]
    bound = abs(dcubic)*norm(xp)**3+abs(dlinear)*norm(xp)+norm(P)*norm(dq)+dk*norm(dr)
    assert bound.bit_length() == observation["cost"] and bound < 1 << w
    px = pack(xp, w)
    assert dcubic*px**3+dlinear*px == pack(P, w)*pack(dq, w)+dk*pack(dr, w)

    factors.extend((ell, delta))
    prog = [["mul", i, j] for i, j in ((3,6), (0,7), (1,5), (2,4), (9,10))]
    rows, packed, _ = A["block"](P, prog, factors, (1600,2048,1472,1792,2368))
    vL, vR = (A["unpack"](rows[i]["value"]) for i in (1,4))

    # Reconstruct the selected old tree from its leaves, restoring d^8 per Q.
    # No FData, gate, or finished F polynomial is an input to this reconstruction.
    def lift(tree):
        if isinstance(tree, int):
            c, r = factors[tree]
            return (c*d**8 if tree < 5 else c), r
        (c, p), (e, q) = map(lift, tree["children"])
        k, r = split(p*q%P)
        return c*e*k, r

    (lscale, u), (rscale, v) = map(lift, result["binary_best"]["children"])
    assert (lscale, u) == (d**16*vL[0], vL[1])
    assert (rscale, v) == (d**24*vR[0], vR[1])
    fq, fr = divmod(u*v, P)
    k, rp = split(fr)
    f0, _, Du, _, kE, legacy = Att["make"](data, cdata, tdata, packet/"export-primitive-terminal-grid.py")
    assert rp == f0 and u*v == P*fq+k*f0
    gf = lscale*rscale*k
    assert gf == vL[0]*vR[0]*k*d**40 and sha(mag(gf)) == result["F_content"] == legacy["F_content"]

    ct, tt = cdata.read_text(), tdata.read_text()
    cc = int(re.search(r"^def groupedCommon : Int := (\d+)$", ct, re.M)[1])
    cl = int(re.search(r"^def groupedLocal : Int := (\d+)$", ct, re.M)[1])
    tau0 = int(re.search(r"^def tau0 : Int := (\d+)$", tt, re.M)[1])
    c0, crem = divmod(cc, d**20)
    t0, trem = divmod(tau0, d)
    f1, frem = divmod(gf, d**40)
    assert not (crem or trem or frem) and min(c0, cl, f1, kE, t0) > 0
    small = c0*cl*f1*kE*t0
    assert small == 4**20*161280**5*180*13**94*d**33*Dl**5*Du
    large = 4**20*161280**5*180*D**94*Dl**5*Du
    assert large == cc*cl*gf*kE*tau0 == d**61*small
    assert (small.bit_length(), large.bit_length()) == (40248,83637)
    result["f_tree_actual"] = dict(
        binary_cost_bits=[z["cost_bits"] for z in packed],
        binary_widths=[z["width"] for z in packed], final_grid_peak=result["final_grid_peak"],
        normalized_content_bits=f1.bit_length(), normalized_content=sha(mag(f1)),
        terminal_local_bits=k.bit_length(), terminal_local=sha(mag(k)), terminal_quotient=fp(fq),
        scalar_small_bits=small.bit_length(), scalar_large_bits=large.bit_length(),
        scalar_small=sha(mag(small)), scalar_large=sha(mag(large)))
    fdata = (ell, (sx,xp,db,dcubic,dlinear,dq,dr,dk), rows, k, fq)
    return result, q4, others, fdata

def f_tree_lean(ell,delta,rows,k,fq):
    n="RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveF.Data"
    def ls(p):
        return "[\n    "+",\n    ".join(map(str,p))+"\n  ]"
    def obs(name,q,r,k):
        return f"def {name} : Observation := ⟨{k}, {ls(q)}, {ls(r)}⟩\n\n"
    ec,er=ell
    s,x,db,dc,dl,dq,dr,dk=delta
    hdr=f"""module

public import RKCert.ReviewedNative.SDIRK8CenteredOtherMomentsData

@[expose] public section

namespace {n}
open IntegerPolyRootReplay
open CenteredF.OtherData (Observation)

def ellContent : Int := {ec}
def ellResidue : ZP := {ls(er)}

def centerContent : Int := {s}
def centerResidue : ZP := {ls(x)}

def deltaCommon : Int := {db}
def deltaCubic : Int := {dc}
def deltaLinear : Int := {dl}

"""
    out=hdr+obs("deltaObs",map(int,dq),map(int,dr),dk)
    for name,row in zip(("q3Delta","left","q1Ell","q2Q4","right"),rows,strict=True):
        _,r=row["value"];_,h,q=row["check"]["mul"]
        out+=obs(name,q,r,h)
    return out+f"def finalLocal : Int := {k}\ndef finalQuotient : ZP := {ls(map(int,fq))}\n\nend {n}\n"

def f_gate(i,grid):
    ns="RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveF"
    if not grid:
        row=("q3Delta","left","q1Ell","q2Q4","right")[i]
        a,b=(("q3","deltaValue"),("q0","q3DeltaRow.out"),("q1","ellValue"),
             ("q2","q4"),("q1EllRow.out","q2Q4Row.out"))[i]
        w=(1600,2048,1472,1792,2368)[i]
        return f"""module

public import AuditSDIRK8PrimitiveFMultiplication

public section
namespace {ns}

set_option exponentiation.threshold {w} in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem {row}_checked : productOK {a} {b} {row}Row := by
  exact @of_decide_eq_true (productOK {a} {b} {row}Row)
    (productDecide {a} {b} {row}Row) rfl

end {ns}
"""
    lo=(-27,-16,-5,6,17)[i]
    lo=f"({lo})" if lo<0 else str(lo)
    return f"""module

public import RKCert.ReviewedNative.IntegerPolyScaledGridObservation
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessData
public import RKCert.ReviewedNative.SDIRK8PrimitiveEAttachmentData
public import RKCert.ReviewedNative.SDIRK8PrimitiveFData

public section
namespace {ns}
open IntegerPolyRootReplay IntegerPolyRootReplay.GridObservation

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem final_block_{i}_checked :
    checkScaled Data.left.residue Data.right.residue P Data.finalQuotient
      PrimitiveEAttachment.Data.f0 Data.finalLocal
      ((List.range 11).map (fun j => {lo}+(Int.ofNat j))) = true := by
  decide +kernel

end {ns}
"""

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("seed","cdata","tdata","packet"):
        p.add_argument(n,type=Path)
    out=p.add_mutually_exclusive_group()
    out.add_argument("--q4-lean",action="store_true")
    out.add_argument("--other-lean",action="store_true")
    out.add_argument("--fixed-gate",type=int,choices=range(3))
    out.add_argument("--f-tree-lean",action="store_true")
    out.add_argument("--f-band",type=int,choices=range(5))
    out.add_argument("--f-grid",type=int,choices=range(5))
    a=p.parse_args()
    if a.fixed_gate is not None:
        return sys.stdout.write(centered(a.packet)["fixed_gate"](a.fixed_gate))
    if a.f_band is not None:
        return sys.stdout.write(f_gate(a.f_band,False))
    if a.f_grid is not None:
        return sys.stdout.write(f_gate(a.f_grid,True))
    summary,pilot,others,fdata=make(a.seed,a.cdata,a.tdata,a.packet)
    if a.q4_lean:
        sys.stdout.write(centered(a.packet)["q4_lean"](*pilot))
    elif a.other_lean:
        sys.stdout.write(centered(a.packet)["others_lean"](*others))
    elif a.f_tree_lean:
        sys.stdout.write(f_tree_lean(*fdata))
    else:
        print(json.dumps(summary,indent=2,sort_keys=True))

if __name__=="__main__":
    main()
