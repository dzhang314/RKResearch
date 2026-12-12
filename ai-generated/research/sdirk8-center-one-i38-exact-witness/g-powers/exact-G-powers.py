#!/usr/bin/env python3
"""Only G^3 through G^7 from the already verified G^2 width-five bank."""
from hashlib import sha256
from pathlib import Path
from types import ModuleType
import json
import re
import sys

BASE = "241b54eba1c542fbeed94406c0c0071921606ebf"
SQUARE = "ai-generated/research/sdirk8-center-one-i38-exact-witness/g-square/exact-G-square.py"
SQUARE_GEN_SHA = "b11fe7195c8cb5dfab9051482582feef3552c0477e1001ccadb851dd05172acc"
SQUARE_RECEIPT_SHA = "17cc34658f334a005e843566ffea7c3d584e6eee4790e28b4db894de5c684a19"
SQUARE_SOURCE_SHA = "4248a050730c8cfa43c3892dde89c68468fd1345e295af1c7581072bc56e3158"
SQUARE_ORDER_SHA = "be21526acc2e6e8312de409c6208fb5e5992fccf0f6b57af13d934512c3df3de"
WIDTH, CAP, BITS, MODEL_CAP, AUDIT_CAP = 5, 387, 6144, 96, 6200
GROUPS = (("34",(3,4),"Square"),("56",(5,6),"34"),("7",(7,),"56"))
AUDIT = {"integer_mul": 0, "register_bits": 0}


def need(test, what):
    if not test:
        raise ValueError(what)


def pinned(path, digest, byte_cap):
    need(path.is_file() and path.stat().st_size <= byte_cap, f"{path.name}: size")
    buf = path.read_bytes()
    need(sha256(buf).hexdigest() == digest, f"{path.name}: SHA")
    return buf


def load_source(path, digest, name):
    data = pinned(path, digest, 65536)
    m = ModuleType(name)
    m.__file__ = str(path)
    sys.modules[name] = m
    exec(compile(data, str(path), "exec"), m.__dict__)
    return m


def reg(x):
    bits = abs(x).bit_length()
    need(bits <= BITS, "independent register cap")
    AUDIT["register_bits"] = max(AUDIT["register_bits"], bits)
    return x


def mul(x, y):
    AUDIT["integer_mul"] += 1
    need(AUDIT["integer_mul"] <= AUDIT_CAP, "independent integer multiplication cap")
    return reg(x*y)


def raw_convolution(P, G, n, exponent, powers, cubic):
    # Independent raw Z[x,u] convolution, one reduction after
    # accumulating all temporal pairs; no helper vmul/acc.
    raw = [[0]*3 for _ in range(5)]
    for j in range(n+1):
        a, b = P[j], G[n-j]
        align = powers[exponent-a.e-b.e]
        for s, av in enumerate(a.c):
            for t, bv in enumerate(b.c):
                if av and bv:
                    row, col = s//2+t//2,s%2+t%2
                    raw[row][col] = reg(raw[row][col]+mul(mul(av, bv), align))
    reduced = [[reg(a+c),reg(b+c+c)] for a,b,c in raw]
    for idx in (4,3):
        a,b = reduced[idx]
        reduced[idx] = [0,0]
        for tick,(c,d) in enumerate(cubic):
            ac,ad,bc,bd = mul(a,c),mul(a,d),mul(b,c),mul(b,d)
            dest = reduced[idx-3+tick]
            dest[0] = reg(dest[0]+ac+bd)
            dest[1] = reg(dest[1]+ad+bc+bd+bd)
    return tuple(k for row in reduced[:3] for k in row)


def render_step(B, k, row):
    data = ",\n  ".join(B.lean_slot(x) for x in row)
    prev = "i38FiveGSquareBank" if k == 3 else f"i38FiveGPower{k-1}Bank"
    fit = "i38_five_G_square_bank_fits" if k == 3 else f"i38_five_G_power{k-1}_bank_fits"
    return f"""def i38FiveGPower{k}Data : Fin 5→A01Scaled := ![
  {data}
]

def i38FiveGPower{k}Bank : A01Window :=
  fun j=>if h : j < 5 then i38FiveGPower{k}Data ⟨j,h⟩ else a01ScaledCast 0

private theorem i38_five_G_power{k}_decision (j : Fin 5) :
    A01SameAtCommonScale ((a01WindowMul {prev} i38FiveGWindow) j.val)
      (i38FiveGPower{k}Data j) := by
  fin_cases j <;> unfold A01SameAtCommonScale <;> decide

theorem i38_five_G_power{k}_bank_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) :
    A01WindowFits a u w 5 i38FiveGPower{k}Bank ((centerOneI38FiveDiagonal a u w)^{k}) := by
  let G:=centerOneI38FiveDiagonal a u w
  have g : A01WindowFits a u w 5 i38FiveGWindow G :=
    i38_five_path_window_fits a u w inverse clean cubic 0
  have p : A01WindowFits a u w 5 {prev} (G^{k-1}) :=
    {fit} a u w inverse clean cubic
  apply i38_power_bank_step_fits a u w inverse clean cubic G {k-1} {prev} _ p g
  intro j hj
  simpa only [i38FiveGPower{k}Bank,dif_pos hj] using i38_five_G_power{k}_decision ⟨j,hj⟩

"""


def collector():
    return """def i38FiveGPowerBank : Fin 8→A01Window :=
  ![a01WindowC (a01ScaledCast 1),i38FiveGWindow,i38FiveGSquareBank,
    i38FiveGPower3Bank,i38FiveGPower4Bank,i38FiveGPower5Bank,i38FiveGPower6Bank,i38FiveGPower7Bank]

theorem i38_five_G_power_bank_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (k : Fin 8) :
    A01WindowFits a u w 5 (i38FiveGPowerBank k) ((centerOneI38FiveDiagonal a u w)^k.val) := by
  fin_cases k
  · change A01WindowFits a u w 5 (a01WindowC (a01ScaledCast 1))
      ((centerOneI38FiveDiagonal a u w)^0)
    rw [pow_zero]
    simpa only [a01_unit_read_cast,Int.cast_one,C_1] using
      a01_window_const_fits a u w 5 (a01ScaledCast 1)
  · change A01WindowFits a u w 5 i38FiveGWindow ((centerOneI38FiveDiagonal a u w)^1)
    rw [pow_one]
    exact i38_five_path_window_fits a u w inverse clean cubic 0
  · exact i38_five_G_square_bank_fits a u w inverse clean cubic
  · exact i38_five_G_power3_bank_fits a u w inverse clean cubic
  · exact i38_five_G_power4_bank_fits a u w inverse clean cubic
  · exact i38_five_G_power5_bank_fits a u w inverse clean cubic
  · exact i38_five_G_power6_bank_fits a u w inverse clean cubic
  · exact i38_five_G_power7_bank_fits a u w inverse clean cubic

"""


def render(B, prefix, pred, ks, rows):
    return (f"""module

public import RKCert.ReviewedNative.{prefix}I38GPower{pred}
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Adjacent diagonal powers reuse the immediately preceding
checked width-five bank. No coefficient is stored twice. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)

variable {{R : Type*}} [CommRing R]

""" + "".join(render_step(B,k,rows[k]) for k in ks)
        + (collector() if ks == (7,) else "")
        + "end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical\n").encode()


def main():
    need(len(sys.argv)==5, "usage: exact-G-powers.py <repo> <witness-receipt> <accepted-square-receipt> <absent-output>")
    repo,witness,square,out = map(Path,sys.argv[1:])
    need(repo.is_dir() and not out.exists() and not out.is_symlink(), "fresh output")
    need(not out.resolve().is_relative_to(repo.resolve()), "output outside checkout")
    sys.set_int_max_str_digits(2200)
    S = load_source(repo/SQUARE,SQUARE_GEN_SHA,"pinned_i38_g_square_source")
    B = load_source(repo/S.MODEL,S.MODEL_SHA,"pinned_i38_g_powers_helper")
    need(S.PREFIX=="SDIRK8CleanOpeningArchiveVerticalCenter1" and S.WIDTH==WIDTH and B.D==1470,
         "prior bank interface")
    pr = json.loads(pinned(witness,S.WITNESS_SHA,2*1024**2))
    sr = json.loads(pinned(square,SQUARE_RECEIPT_SHA,65536))
    need(sr["source_sha256"]==SQUARE_SOURCE_SHA and sr["order_sha256"]==SQUARE_ORDER_SHA
         and sr["generator_sha256"]==SQUARE_GEN_SHA and sr["witness_receipt_sha256"]==S.WITNESS_SHA,
         "accepted G² receipt provenance")
    project,prefix=S.PROJECT,S.PREFIX
    checked = {name: pinned(repo/project/(prefix+name+".lean"),h,65536)
               for name,h in S.PINS.items()}
    sq_src = pinned(repo/project/(prefix+"I38GPowerSquare.lean"),SQUARE_SOURCE_SHA,65536)
    B.CUBIC = ((1470**2*268,-1470**2*111),(-1470*1785,1470*735),(2880,-1080))
    B.MAX_D_POWER, B.MAX_BITS, B.MAX_MUL=CAP,BITS,MODEL_CAP
    B.POW=tuple(1470**j for j in range(CAP+1))

    def decode(o, limit):
        e=o["exponent"]
        need(type(e) is int and 0<=e<=limit and len(o["numerator"])==6,"finite source slot")
        need(all(type(x) is str and len(x)<=1852 and re.fullmatch(r"-?(0|[1-9][0-9]*)",x)
                 for x in o["numerator"]), "canonical decimal bound")
        return B.E(B.vals(tuple(int(x) for x in o["numerator"])),e)

    prior=tuple(decode(z,1+95*n) for n,z in enumerate(pr["candidate_G"][:WIDTH]))
    need(tuple(z.e for z in prior)==S.EXPONENTS and len(prior)==WIDTH,"literal G slots")
    d=decode(pr["raw_D"],47)
    a=B.E(B.X,1)
    g1=(a*a)*(d*d)
    G=(a,g1)+prior[2:]
    need(d.e==47 and B.equal(a,prior[0],CAP) and B.equal(g1,prior[1],CAP),"stock G0/G1")
    need([z.e for z in G]==sr["input_exponents"],"unchanged exact G input scale")
    need(S.flat(checked["I38ScaleData"].decode()).count(S.flat(B.lean_slot(d)))==1,"paid d")
    need(all(S.flat(checked["I38FiveData"].decode()).count(S.flat(B.lean_slot(z)))==1 for z in G[2:]),
         "paid G2/G3/G4")
    prev=tuple(decode(z,2+95*n) for n,z in enumerate(sr["square"]))
    need(len(prev)==WIDTH and tuple(z.e for z in prev)==(2,97,192,285,379),"accepted square shape")
    need(all(S.flat(sq_src.decode()).count(S.flat(B.lean_slot(z)))==1 for z in prev),
         "accepted square literal in canonical Lean source")

    rows={}
    for k in range(3,8):
        row=[]
        for n in range(WIDTH):
            t=B.E(B.ZERO)
            for j in range(n+1):
                t=t+prev[j]*G[n-j]
            e=max(prev[j].e+G[n-j].e for j in range(n+1))
            need(e<=k+95*n and e<=CAP,"grade/scale cap")
            need(t.at(e)==raw_convolution(prev,G,n,e,B.POW,B.CUBIC),"independent exact next power")
            row.append(t)
        prev=rows[k]=tuple(row)

    entries=[]
    sources={}
    for tag,ks,pred in GROUPS:
        name=prefix+f"I38GPower{tag}.lean"
        buf=render(B,prefix,pred,ks,rows)
        need(len(buf)<=128*1024,"per-Lean-source byte cap")
        h=sha256(buf).hexdigest()
        order=f"{h}  {project}/{name}\n".encode()
        entries.append({"file":name,"powers":ks,"source_sha256":h,"order_sha256":sha256(order).hexdigest()})
        sources[name]=(buf,order)
    order=b"".join(v[1] for v in sources.values())
    receipt={
        "baseline":BASE,"scope":"only G^3..G^7, first five slots, adjacent checked steps",
        "generator_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "square_generator_sha256":SQUARE_GEN_SHA,"accepted_square_receipt_sha256":SQUARE_RECEIPT_SHA,
        "accepted_square_source_sha256":SQUARE_SOURCE_SHA,
        "witness_receipt_sha256":S.WITNESS_SHA,"helper_sha256":S.MODEL_SHA,"source_pins":S.PINS,
        "files":entries,"order_sha256":sha256(order).hexdigest(),
        "exponents":{k:[v.e for v in row] for k,row in rows.items()},
        "arithmetic":B.COUNT,"independent":AUDIT,
        "caps":{"temporal_slots":WIDTH,"max_power":CAP,"register_bits":BITS,
                "model_mul":MODEL_CAP,"independent_integer_mul":AUDIT_CAP},
    }
    serial=(json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode()
    need(len(serial)<=8192,"metadata-only receipt cap")
    out.mkdir()
    for name,(buf,suborder) in sources.items():
        (out/name).write_bytes(buf)
        (out/(name+".order")).write_bytes(suborder)
    (out/"source.order").write_bytes(order)
    (out/"receipt.json").write_bytes(serial)
    print("G^3..G^7 only: all 25 new slots agree with independent unreduced convolutions")
    print(f"order={sha256(order).hexdigest()} receipt={sha256(serial).hexdigest()}")


if __name__=="__main__":
    main()
