#!/usr/bin/env python3
"""One selected strict W/W table window through time degree 2; keep rows only."""
from hashlib import sha256
from math import factorial
from pathlib import Path
from types import ModuleType
import ast
import json
import re
import sys

BASE = "65fcbae177f0c9d14e0c254a49821aa7c3eb11d0"
PILOT = "ai-generated/research/sdirk8-center-one-i38-exact-witness/strict-ff-staged/strict-ff-staged.py"
PILOT_SHA = "92ced6571b8fca6b770cee887d769ae2efc54428ba23ec31c0730ea26b0f9fd8"
ACCEPTED_FF = "8e17cf5d1bf1388db4b36d39f35cd671f994908b0e0ed1e36a87cb677dfe71e0"
EXPECTED_READER = "a17dcb54c48d0f58354a644507b1af2288cd51fc88629358ee8054bd52b541ed"
OPTIONS = {"ff01":(False,False,2),"ft":(False,True,3),"tf":(True,False,3),"tt":(True,True,3)}
TIME_KEYS = ((0,0),(1,0),(1,1),(2,0),(2,1),(2,2))
TAKE = ({"ff01":3,"ft":6,"tf":6,"tt":6})
CAP, BITS, MUL_CAP = 200, 4096, 64


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def pin(path,sha,cap):
    need(path.is_file() and path.stat().st_size<=cap,f"{path.name}: size")
    b=path.read_bytes()
    need(sha256(b).hexdigest()==sha,f"{path.name}: SHA")
    return b


def load(path,digest,name):
    b=pin(path,digest,65536)
    m=ModuleType(name)
    m.__file__=str(path)
    sys.modules[name]=m
    exec(compile(b,str(path),"exec"),m.__dict__)
    return m


def literal_array(text,marker,rows):
    need(text.count(marker)==1,"literal bank marker")
    lines=text.split(marker,1)[1].split("\n]",1)[0].splitlines()
    need(len(lines)==rows,"literal bank shape")
    return lines


def read_selected_powers(B,text,k,width):
    symbol="i38FiveGSquareData" if k==2 else f"i38FiveGPower{k}Data"
    marker=f"def {symbol} : Fin 5→A01Scaled := ![\n"
    lines=literal_array(text,marker,5)
    out=[]
    for j,line in enumerate(lines[:width]):
        t=line.strip().rstrip(",").replace("⟨","(").replace("⟩",")")
        need(len(t)<=8500 and re.fullmatch(r"[(),\-0-9 ]+",t),"bounded selected power literal")
        x,e=ast.literal_eval(t)
        need(type(e) is int and 0<=e<=k+95*j and len(x)==3
             and all(len(p)==2 and all(type(z) is int for z in p) for p in x),
             "selected power grade")
        out.append(B.E(B.vals(tuple(z for p in x for z in p)),e))
    return tuple(out)


def weights_read_ff(text):
    marker="def i38StrictFFStageWeights : Fin 3→Fin 8→ℤ×ℤ :=\n  !["
    need(text.count(marker)==1,"accepted ff weights marker")
    s="["+text.split(marker,1)[1].split("\n\n",1)[0].replace("![","[")
    need(len(s)<=1024 and re.fullmatch(r"[\[\](),\-0-9\s]+",s),"accepted ff weights literal")
    p=ast.literal_eval(s)
    need(len(p)==3 and all(len(r)==8 for r in p),"accepted ff weights shape")
    return tuple(tuple(x for x in row) for row in p)


def weights_calc(rear,front):
    f= ((2,6),(2,-4),(-8,4),(0,0)) if front else ((-2,-6),(0,10),(10,-8),(-8,4))
    b= ((0,2,4,2),(2,4,-2,-4),(0,0,-2,2),(0,0,0,0)) if rear else (
         (0,-2,-4,-2),(-2,-2,6,6),(2,4,0,-6),(0,0,-2,2))
    m=tuple(40320//factorial(i) for i in range(9))
    table=[]
    for r in range(3):
        d=[[0,0] for _ in range(8)]
        for i,(a,u) in enumerate(f):
            for j in range(4):
                k=max(0,3-front-i)+max(0,3-rear-j)
                for x,c in ((k,m[i+j+2]),(k+1,-m[i+j+1])):
                    d[x][0]+=a*b[j][r]*c
                    d[x][1]+=u*b[j][r]*c
        need(all(abs(x).bit_length()<=22 for p in d for x in p),"small affine entries")
        table.append(tuple(tuple(p) for p in d))
    return tuple(table)


def render(S,B,selector,data,weights):
    rear,front,_=OPTIONS[selector]
    br,bf=str(rear).lower(),str(front).lower()
    tag=("FF" if selector=="ff01" else selector.upper())
    prefix=f"i38Strict{tag}"
    dep="" if selector!="ff01" else f"""public import RKCert.ReviewedNative.{S.PREFIX}I38StrictTablePilot
import all RKCert.ReviewedNative.{S.PREFIX}I38StrictTablePilot
"""
    s=f"""module

public import RKCert.ReviewedNative.{S.PREFIX}I38ThreeMomentRows
{dep}import Mathlib.Tactic.FinCases

@[expose] public section

/-! The strict W/W {tag} cell uses six short affine row keys.
Only the new rows are stored, not the whole moment values. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)

"""
    terms=[B.lean_slot(x) for x in data]
    if selector=="ff01":
        terms.extend(f"i38StrictFFStageRows {r}" for r in range(3))
    need(len(terms)==6,"exact six row selectors")
    s+=f"def {prefix}RowData : Fin 6→A01Scaled := ![\n  "+",\n  ".join(terms)+"\n]\n\n"
    wf="i38StrictFFStageWeights" if selector=="ff01" else prefix+"Weights"
    if selector!="ff01":
        grid=",\n  ".join("!["+",".join(f"({c},{d})" for c,d in row)+"]" for row in weights)
        s+=f"def {wf} : Fin 3→Fin 8→ℤ×ℤ := ![\n  "+grid+"\n]\n\n"
    s+=f"""private theorem {prefix}_weights (r : Fin 3) (k : Fin 8) :
    {wf} r k=i38MomentWeightInt .strict true true {br} {bf} (i38ThreeMomentRearLift r) k := by
"""
    s+=("  exact i38_strict_ff_weight_check r k\n\n" if selector=="ff01" else
        "  fin_cases r <;> fin_cases k <;> decide\n\n")
    s+=f"""private theorem {prefix}_bound (j : Fin 6) (k : Fin 8) :
    (i38FiveGPowerBank k (i38ThreeMomentShift j)).exponent ≤ i38ThreeMomentScale j := by
"""
    s+=("  fin_cases j\n"+"  · fin_cases k <;> decide\n"*3+
        "".join(f"  · exact i38_strict_ff_exponent_bound {r} k\n" for r in range(3))+"\n"
        if selector=="ff01" else "  fin_cases j <;> fin_cases k <;> decide\n\n")
    s+=f"""private theorem {prefix}_rows (j : Fin 6) :
    A01SameAtCommonScale
      (i38AffineMomentRow (i38ThreeMomentScale j) ({wf} (i38ThreeMomentRear j))
        i38FiveGPowerBank (i38ThreeMomentShift j)) ({prefix}RowData j) := by
"""
    s+=("  fin_cases j\n"+"  · unfold A01SameAtCommonScale; decide\n"*3+
        "".join(f"  · exact i38_strict_ff_row_check {r}\n" for r in range(3))+"\n"
        if selector=="ff01" else "  fin_cases j <;> unfold A01SameAtCommonScale <;> decide\n\n")
    s+=f"""def {prefix}Window : A01Window := i38ThreeMomentWindow {prefix}RowData

variable {{R : Type*}} [CommRing R]

theorem i38_strict_{tag.lower()}_three_window_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) :
    let G:=centerOneI38FiveDiagonal a u w
    let d:=centerOneI38ScaleRead a u w
    A01WindowFits a u w 3 {prefix}Window
      (a01PairTable G (historicalWord .strict) (i38StockLeg G (C u) true)
        (i38StockLeg G (1+C (d^2)*X) true) {br} {bf}) :=
  i38_three_moment_window_fits a u w inverse clean cubic .strict true true {br} {bf}
    {prefix}RowData {wf} {prefix}_weights {prefix}_bound {prefix}_rows

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
"""
    return tag,s


def main():
    need(len(sys.argv)==6,"usage: strict-moment-rows.py <repo> <witness> <strict-receipt> <selector> <absent-output>")
    repo,wit,old,selector,out=Path(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4],Path(sys.argv[5])
    need(selector in OPTIONS,"exact four allowed selector names")
    rear,front,width=OPTIONS[selector]
    need(repo.is_dir() and not out.exists() and not out.is_symlink(),"fresh output")
    need(not out.resolve().is_relative_to(repo.resolve()),"outside checkout")
    sys.set_int_max_str_digits(1300)
    S=load(repo/PILOT,PILOT_SHA,"pinned_w_ff_stage")
    B=load(repo/S.MODEL,S.MODEL_SHA,"pinned_w_ff_model")
    need(B.D==1470 and S.BITS==BITS and S.CAP==CAP,"unchanged strict pilot arithmetic caps")
    src={k:pin(repo/S.PROJECT/(S.PREFIX+k+".lean"),h,131072) for k,h in S.PINS.items()}
    ff=pin(repo/S.PROJECT/(S.PREFIX+"I38StrictTablePilot.lean"),ACCEPTED_FF,32768).decode()
    pin(repo/S.PROJECT/(S.PREFIX+"I38ThreeMomentRows.lean"),EXPECTED_READER,16384)
    W=json.loads(pin(wit,S.WITNESS_SHA,2*1024**2))
    old_data=json.loads(pin(old,S.STRICT_SHA,192*1024))
    B.CUBIC=((1470**2*268,-1470**2*111),(-1470*1785,1470*735),(2880,-1080))
    B.MAX_D_POWER,B.MAX_BITS,B.MAX_MUL=CAP,BITS,MUL_CAP
    B.POW=tuple(1470**i for i in range(CAP+1))
    D=S.decode_json(B,W["raw_D"],47)
    a=B.E(B.X,1)
    s=D*D
    g1=(a*a)*s
    need(D.e==47 and B.equal(a,S.decode_json(B,W["candidate_G"][0],1),CAP)
         and B.equal(g1,S.decode_json(B,W["candidate_G"][1],95),CAP),"unchanged selected diagonal")
    need(S.flat(src["I38ScaleData"].decode()).count(S.flat(B.lean_slot(D)))==1,"literal selected d")
    G=(a,g1)
    if width==3:
        g2=S.decode_json(B,W["candidate_G"][2],189)
        need(S.flat(src["I38FiveData"].decode()).count(S.flat(B.lean_slot(g2)))==1,"literal selected G2")
        G+=(g2,)
    P={0:(B.E(B.ONE),)+(B.E(B.ZERO),)*(width-1),1:G}
    for k,tag in ((2,"Square"),(3,"34"),(4,"34"),(5,"56"),(6,"56"),(7,"7")):
        P[k]=read_selected_powers(B,src["I38GPower"+tag].decode(),k,width)
    ws=weights_read_ff(ff) if selector=="ff01" else weights_calc(rear,front)
    s2=s*s if width==3 else None
    rows,metrics=[],[]
    for n in range(width):
        S.DIRECT={"graded_terms":0,"register_bits":0}
        mul_before=B.COUNT["model_mul"]
        outrow=[S.read_row(B,ws[r],P,n-r,7+95*(n-r)) for r in range(n+1)]
        z=outrow[0]
        if n>=1:
            z=z+s*outrow[1]
        if n==2:
            z=z+s2*outrow[2]
        target=S.decode_json(B,old_data["table"][int(rear)][int(front)][n],CAP)
        need(B.equal(z,target,CAP),"existing strict table receipt, same selected cell")
        need(B.COUNT["model_mul"]-mul_before<=28,"per-cell graded multiplication cap")
        rows.extend(outrow)
        metrics.append({"n":n,"rows":n+1,"input_exponents":[x.e for x in outrow],
                        "model_mul":B.COUNT["model_mul"]-mul_before,**S.DIRECT})
    need(len(rows)==TAKE[selector],"no other row")
    tag,key=render(S,B,selector,rows,ws)
    data=key.encode()
    need(len(data)<=65536,"one module source byte cap")
    name=S.PREFIX+f"I38Strict{tag}Window.lean"
    sh=sha256(data).hexdigest()
    order=f"{sh}  {S.PROJECT}/{name}\n".encode()
    proof={
        "base":BASE,"selector":selector,"scope":"strict W/W selected Bool cell only; no whole moment values emitted",
        "cells":metrics,"reuse_accepted_ff2":selector=="ff01",
        "arithmetic":B.COUNT,"source_pins":S.PINS,"pilot_source":PILOT_SHA,
        "accepted_FF_sha256":ACCEPTED_FF,"width_three_reader_sha256":EXPECTED_READER,
        "helper":S.MODEL_SHA,"prior_witness":S.WITNESS_SHA,"prior_strict_receipt":S.STRICT_SHA,
        "generator_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_sha256":sh,"order_sha256":sha256(order).hexdigest(),
        "caps":{"slots":width,"exp":CAP,"bits":BITS,"model_mul":MUL_CAP,"per_cell_model_mul":28,"per_cell_terms":24},
    }
    receipt=(json.dumps(proof,indent=2,sort_keys=True)+"\n").encode()
    out.mkdir()
    (out/name).write_bytes(data)
    (out/"source.order").write_bytes(order)
    (out/"receipt.json").write_bytes(receipt)
    print(f"strict {selector}: {len(rows)} new affine rows match {width} old table cells; no table values emitted")
    print(f"source={sh} order={sha256(order).hexdigest()} receipt={sha256(receipt).hexdigest()}")


if __name__=="__main__":
    main()
