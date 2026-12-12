#!/usr/bin/env python3
"""Only three weighted rows for the prior strict W/W ff slot-2 moment."""
from hashlib import sha256
from math import factorial
from pathlib import Path
from types import ModuleType
import ast
import json
import re
import sys

BASE = "36f07d85a89c13af57ae35cb1d4a0aff15505910"
PROJECT = "ai-generated/lean/RKCert/ReviewedNative"
PREFIX = "SDIRK8CleanOpeningArchiveVerticalCenter1"
MODEL = "ai-generated/research/sdirk8-center-one-b2-initial-q-exact-pilot/exact-b2-initial-q.py"
MODEL_SHA = "6acdbbbe51d151f910c9f2eb0140847c2c1939a7edbcbd45cf026ce07d7875eb"
WITNESS_SHA = "c9b8821389d290e451c46a89d39d6fb435d03f9a0ce5df82d8e3ebfc056e1aba"
STRICT_SHA = "e4b50b8d0d92c13f0c7bdcb44610adfa7b82f3c56d3aa53d1720db48976758ae"
SEED_SHA = "d2d70c92b8931c98df1c54d463cd133e85712db3dd74647dde257d46a4ba5686"
PINS = {
    "A01SixModel":"eaaafb1c523818d9271ae1e572dd74ae9f3fd7b9ffec1d970de3692fd10cce3c",
    "I38FiveData":"189093d276f5b987d35bcb07178031fff351e22b4047d0888fd96137763408a4",
    "I38ScaleData":"d95c279ce3f90a499d71df711197880bb24f4001c4babee5a4696175f7e1aa28",
    "I38MomentLegGrading":"e6c80e188251309d695726d6e9c525a8907147fdad75790b92324150f842bdb1",
    "I38MomentPowerRead":"c6e5fa2a5a132536d103a0718c055f03a1ee6821e96879c72684b2e6c900073e",
    "I38FiveMomentBank":"467a48ddf4f368da266b99f77f39db723ff12080f8f0883076605c15bd326904",
    "I38GPowerSquare":"4248a050730c8cfa43c3892dde89c68468fd1345e295af1c7581072bc56e3158",
    "I38GPower34":"f05e658977ba6fc0430c1ea0c08ab9603a7eb92aa74516d4c7896f9b37c5d13b",
    "I38GPower56":"fcd7a24598c05c683e3ae35ae66ade08f6c597d373b81d6b6329b609ea4559af",
    "I38GPower7":"0c92a36eacb382826199935b5158b6f87577a97d2256881d84e98fc98004b5c1",
}
AFFINE_LIMB = "93fc6a38bec61605f587eb620a74b0dd0f8dd303ddf273d256ce2677306716b5"
AFFINE_ROWS = "66ce6448bc200d68d52455acf430e7a4c4dffabd6359282797debe55fa3fbb80"
CAP, BITS, MUL_CAP = 200, 4096, 64
DIRECT = {"graded_terms":0,"register_bits":0}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def pin(path, digest, byte_cap):
    need(path.is_file() and path.stat().st_size <= byte_cap, f"{path.name}: size")
    b=path.read_bytes()
    need(sha256(b).hexdigest()==digest,f"{path.name}: SHA")
    return b


def flat(s):
    return re.sub(r"\s+","",s)


def reg(n):
    bits=abs(n).bit_length()
    need(bits<=BITS,"direct limb register cap")
    DIRECT["register_bits"]=max(DIRECT["register_bits"],bits)
    return n


def decode_json(B, s, exp_lim):
    e=s["exponent"]
    need(type(e) is int and 0<=e<=exp_lim and len(s["numerator"])==6,"exact JSON slot")
    need(all(type(z) is str and len(z)<=1234 and re.fullmatch(r"-?(0|[1-9][0-9]*)",z)
             for z in s["numerator"]),"canonical selected decimal input")
    return B.E(B.vals(tuple(int(z) for z in s["numerator"])),e)


def read_lean_prefix(B, source, symbol, count, exponent_bound):
    marker=f"def {symbol} : Fin {count}→A01Scaled := ![\n"
    s=source.decode()
    need(s.count(marker)==1,"unique literal power block")
    lines=s.split(marker,1)[1].split("\n]",1)[0].splitlines()
    need(len(lines)==count,"known power block width")
    values=[]
    for n,line in enumerate(lines[:3]):
        core=line.strip().rstrip(",").replace("⟨","(").replace("⟩",")")
        need(len(core)<=8500 and re.fullmatch(r"[(),0-9\- ]+",core),"selected exact power token list")
        x,e=ast.literal_eval(core)
        need(type(e) is int and 0<=e<=exponent_bound(n) and len(x)==3
             and all(len(y)==2 and all(type(z) is int for z in y) for y in x),
             "selected exact power grade")
        values.append(B.E(B.vals(tuple(z for y in x for z in y)),e))
    return tuple(values)


def moment_weights():
    # Only the two false W legs. The exact Lean weight check will
    # compare these small integers against the generic symbolic grid.
    f=((-2,-6),(0,10),(10,-8),(-8,4))
    b=((0,-2,-4,-2),(-2,-2,6,6),(2,4,0,-6),(0,0,-2,2))
    mass=tuple(40320//factorial(j) for j in range(9))
    rows=[]
    for r in range(3):
        W=[[0,0] for _ in range(8)]
        for i,(a,u) in enumerate(f):
            for j in range(4):
                k=6-i-j
                for p,m in ((k,mass[i+j+2]),(k+1,-mass[i+j+1])):
                    W[p][0]+=a*b[j][r]*m
                    W[p][1]+=u*b[j][r]*m
        need(all(abs(z).bit_length()<=22 for p in W for z in p),"affine integer weight cap")
        rows.append(tuple(tuple(p) for p in W))
    return tuple(rows)


def read_row(B, weights, P, t, scale):
    z=[0]*6
    alt=B.E(B.ZERO)
    for k,(c,d) in enumerate(weights):
        value=P[k][t]
        need(value.e<=scale,"common row scale")
        if (c,d)==(0,0):
            continue
        DIRECT["graded_terms"]+=1
        need(DIRECT["graded_terms"]<=24,"three rows by eight powers")
        m=B.POW[scale-value.e]
        c0,d0=reg(m*c),reg(m*d)
        for j in range(3):
            a,b=value.c[2*j:2*j+2]
            z[2*j]=reg(z[2*j]+c0*a+d0*b)
            z[2*j+1]=reg(z[2*j+1]+c0*b+d0*a+2*d0*b)
        alt=alt+B.E((c,d,0,0,0,0))*value
    result=B.E(B.vals(z),scale)
    need(B.equal(result,alt,CAP),"independent six-coordinate affine row")
    return result


def lean_source(B, seed, weights, rows):
    mark="private theorem i38_strict_table_ff_two_check"
    need(seed.count(mark)==1,"unique old decision boundary")
    prefix=seed.split(mark,1)[0]
    old=f"public import RKCert.ReviewedNative.{PREFIX}I38FiveMomentBank\n"
    need(prefix.count(old)==1,"seed dependency boundary")
    prefix=prefix.replace(old,old+
        f"public import RKCert.ReviewedNative.{PREFIX}I38AffineMomentRows\n"+
        "import Mathlib.Tactic.FinCases\n")
    prefix=prefix.replace("open Polynomial\n","open Polynomial\nopen scoped BigOperators\n")
    weight_source=",\n  ".join("!["+",".join(f"({a},{b})" for a,b in row)+"]" for row in weights)
    row_source=",\n  ".join(B.lean_slot(x) for x in rows)
    return prefix+"""def i38StrictFFStageWeights : Fin 3→Fin 8→ℤ×ℤ :=
  !["""+weight_source+"""]

def i38StrictFFStageRows : Fin 3→A01Scaled := ![
  """+row_source+"""
]

def i38StrictFFStageExponent (r : Fin 3) : ℕ := 7+95*(2-r.val)

def i38StrictFFRowsAt (r : Fin 4) : A01Scaled :=
  if h : r.val < 3 then i38StrictFFStageRows ⟨r.val,h⟩ else a01ScaledCast 0

private theorem i38_strict_ff_weight_check (r : Fin 3) (k : Fin 8) :
    i38StrictFFStageWeights r k=
      i38MomentWeightInt .strict true true false false ⟨r.val,Nat.lt_trans r.isLt (by decide : 3<4)⟩ k := by
  fin_cases r <;> fin_cases k <;> decide

private theorem i38_strict_ff_exponent_bound (r : Fin 3) (k : Fin 8) :
    (i38FiveGPowerBank k (2-r.val)).exponent≤i38StrictFFStageExponent r := by
  fin_cases r <;> fin_cases k <;> decide

private theorem i38_strict_ff_row_check (r : Fin 3) :
    A01SameAtCommonScale
      (i38AffineMomentRow (i38StrictFFStageExponent r) (i38StrictFFStageWeights r)
        i38FiveGPowerBank (2-r.val))
      (i38StrictFFStageRows r) := by
  fin_cases r <;> unfold A01SameAtCommonScale <;> decide

private theorem i38_strict_table_ff_two_check :
    A01SameAtCommonScale (i38JoinMomentRows 2 i38FiveRearPowers i38StrictFFRowsAt)
      i38StrictTableFalseFalseTwoExact := by
  unfold A01SameAtCommonScale
  decide

variable {R : Type*} [CommRing R]

private theorem i38_strict_ff_row_read (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (r : Fin 4) (hr : r.val≤2) :
    let G:=centerOneI38FiveDiagonal a u w
    a01UnitRead a u w (i38StrictFFRowsAt r)=
      ∑ k : Fin 8,i38MomentAffineRead u (i38MomentWeightInt .strict true true false false r k)*
        (G^k.val).coeff (2-r.val) := by
  let G:=centerOneI38FiveDiagonal a u w
  have elig : r.val < 3 := Nat.lt_succ_of_le hr
  let rr : Fin 3:=⟨r.val,elig⟩
  have id : (⟨rr.val,Nat.lt_trans rr.isLt (by decide : 3<4)⟩:Fin 4)=r := Fin.ext rfl
  have gfit (k : Fin 8) : a01UnitRead a u w (i38FiveGPowerBank k (2-rr.val))=(G^k.val).coeff (2-rr.val) :=
    i38_five_G_power_bank_fits a u w inverse clean cubic k (2-rr.val)
      (lt_of_le_of_lt (Nat.sub_le _ _) (by decide : 2<5))
  have e:=a01_same_at_common_scale_read a u w inverse clean cubic _ _
    (i38_strict_ff_row_check rr)
  have h:=i38_affine_moment_row_read a u w inverse clean (i38StrictFFStageExponent rr)
    (i38StrictFFStageWeights rr) i38FiveGPowerBank G (2-rr.val)
    (i38_strict_ff_exponent_bound rr) gfit
  rw [i38StrictFFRowsAt,dif_pos elig]
  change a01UnitRead a u w (i38StrictFFStageRows rr)=_
  rw [←e,h]
  apply Finset.sum_congr rfl
  intro k _
  rw [i38_strict_ff_weight_check rr k,id]

theorem i38_actual_strict_table_ff_coeff_two (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) :
    let G:=centerOneI38FiveDiagonal a u w
    let d:=centerOneI38ScaleRead a u w
    let T:=a01PairTable G (historicalWord .strict) (i38StockLeg G (C u) true)
      (i38StockLeg G (1+C (d^2)*X) true)
    (T false false).coeff 2=a01UnitRead a u w i38StrictTableFalseFalseTwoExact := by
  have h:=i38_join_moment_rows_read a u w inverse clean cubic (centerOneI38FiveDiagonal a u w)
    ((centerOneI38ScaleRead a u w)^2) i38FiveRearPowers i38StrictFFRowsAt
    .strict true true false false 2 (i38_five_rear_powers_read a u w inverse clean cubic)
    (i38_strict_ff_row_read a u w inverse clean cubic)
  exact h.symm.trans (a01_same_at_common_scale_read a u w inverse clean cubic _ _
    i38_strict_table_ff_two_check)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
"""


def main():
    need(len(sys.argv)==6,"usage: strict-ff-staged.py <repo> <witness> <strict-receipt> <old-pilot> <absent-output>")
    repo,wit,strict,old,out=map(Path,sys.argv[1:])
    need(repo.is_dir() and not out.exists() and not out.is_symlink(),"fresh output")
    need(not out.resolve().is_relative_to(repo.resolve()),"outside checkout")
    sys.set_int_max_str_digits(1300)
    src={name:pin(repo/PROJECT/(PREFIX+name+".lean"),digest,131072) for name,digest in PINS.items()}
    witness=json.loads(pin(wit,WITNESS_SHA,2*1024**2))
    rec=json.loads(pin(strict,STRICT_SHA,192*1024))
    seed=pin(old,SEED_SHA,16384).decode()
    helper=pin(repo/MODEL,MODEL_SHA,65536)
    B=ModuleType("pinned_strict_ff_affine_helper")
    B.__file__=str(repo/MODEL)
    sys.modules[B.__name__]=B
    exec(compile(helper,B.__file__,"exec"),B.__dict__)
    need(B.D==1470,"graded existing scale")
    B.CUBIC=((1470**2*268,-1470**2*111),(-1470*1785,1470*735),(2880,-1080))
    B.MAX_D_POWER,B.MAX_BITS,B.MAX_MUL=CAP,BITS,MUL_CAP
    B.POW=tuple(B.D**k for k in range(CAP+1))

    d=decode_json(B,witness["raw_D"],47)
    a=B.E(B.X,1)
    s=d*d
    g1=(a*a)*s
    g2=decode_json(B,witness["candidate_G"][2],189)
    need(d.e==47 and g2.e==189,"actual selected scale")
    need(B.equal(a,decode_json(B,witness["candidate_G"][0],1),CAP)
         and B.equal(g1,decode_json(B,witness["candidate_G"][1],95),CAP),"selected stock diagonal input")
    need(flat(src["I38ScaleData"].decode()).count(flat(B.lean_slot(d)))==1,"literal d")
    need(flat(src["I38FiveData"].decode()).count(flat(B.lean_slot(g2)))==1,"literal G2")
    P={0:(B.E(B.ONE),B.E(B.ZERO),B.E(B.ZERO)),1:(a,g1,g2)}
    for k,tag in ((2,"Square"),(3,"34"),(4,"34"),(5,"56"),(6,"56"),(7,"7")):
        sym="i38FiveGSquareData" if k==2 else f"i38FiveGPower{k}Data"
        P[k]=read_lean_prefix(B,src["I38GPower"+tag],sym,5,lambda n:k+95*n)
    target=decode_json(B,rec["table"][0][0][2],195)
    need(target.e==195 and seed.count(B.lean_slot(target))==1,"byte-identical prior ff slot-2 literal")

    weights=moment_weights()
    rows=[read_row(B,weights[r],P,2-r,7+95*(2-r)) for r in range(3)]
    total=rows[0]+s*rows[1]+(s*s)*rows[2]
    need(B.equal(total,target,CAP),"same independent full moment receipt cell")
    data=lean_source(B,seed,weights,rows).encode()
    lit=B.lean_slot(target).encode()
    need(data.count(lit)==1 and len(data)<=32768,"only original whole-cell literal")
    name=PREFIX+"I38StrictTablePilot.lean"
    sh=sha256(data).hexdigest()
    order=f"{sh}  {PROJECT}/{name}\n".encode()
    info={
        "baseline":BASE,"scope":"only strict W/W ff temporal coefficient 2, staged rows r=0,1,2",
        "source_pins":PINS,"helper_sha256":MODEL_SHA,"witness_sha256":WITNESS_SHA,
        "strict_receipt_sha256":STRICT_SHA,"prior_failed_source_sha256":SEED_SHA,
        "affine_limb_source_sha256":AFFINE_LIMB,"row_join_source_sha256":AFFINE_ROWS,
        "generator_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "out_sha256":sh,"order_sha256":sha256(order).hexdigest(),"original_full_literal_sha256":sha256(lit).hexdigest(),
        "rows":[{"r":r,"temporal_index":2-r,"exponent":rows[r].e,
                 "weights_nonzero":sum(x!=(0,0) for x in weights[r])} for r in range(3)],
        "arithmetic":B.COUNT,"direct":DIRECT,
        "caps":{"max_power":CAP,"max_bits":BITS,"max_model_mul":MUL_CAP,"max_weight_cells":24},
    }
    receipt=(json.dumps(info,indent=2,sort_keys=True)+"\n").encode()
    out.mkdir()
    (out/name).write_bytes(data)
    (out/"source.order").write_bytes(order)
    (out/"receipt.json").write_bytes(receipt)
    print("three strict ff slot-2 rows independently checked; original full-cell literal unchanged")
    print(f"source={sh} order={sha256(order).hexdigest()} receipt={sha256(receipt).hexdigest()}")


if __name__=="__main__":
    main()
