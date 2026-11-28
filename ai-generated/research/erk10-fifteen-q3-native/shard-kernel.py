#!/usr/bin/env python3
"""Separate native kernel reductions of large grade receipts."""
from pathlib import Path
import sys
root=Path(sys.argv[1])/'RKCert/ReviewedNative'
ranks=(0,0,1,2,4,6,8,10,12,13)
head="set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
plan=[]
def emit(name,ps,body):
    p=root/(name+'.lean')
    p.write_text("module\n\n"+"\n".join(f"public import RKCert.ReviewedNative.{n}"for n in ps)+
      "\n\n@[expose] public section\n\nnamespace RKResearch.Certified.ERK10Q3TowerData\n"+
      "open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay\n\n"+head+body+
      "\nend RKResearch.Certified.ERK10Q3TowerData\n")
    plan.append(name)
def by_value(var,num,lead):
    pfx=' '*lead
    return pfx+f"have hlt : {var}.val < {num} := {var}.isLt\n"+\
        pfx+"have hl : "+" ∨ ".join(f"{var}.val = {i}"for i in range(num))+" := by omega\n"+\
        pfx+"rcases hl with "+"|".join("h"+str(i)for i in range(num))+"\n"
def cases(var,num,fn,other=''):
    out=by_value(var,num,2)
    for i in range(num):
        out+=f"  · have hi : {var}=⟨{i},by decide⟩ := Fin.ext h{i}\n    rw [hi]\n    exact {fn(i)}{other}\n"
    return out
for d in range(4,10):
    deps=[]
    if d<9:
        for i in range(ranks[d]):
            n=f"ERK10Q3TowerCheck{d}Step{i:02d}"
            deps.append(n)
            emit(n,["ERK10Q3TowerData"],"".join(
                f"theorem chk_{x}{d}_{i} : check{x} packet {d} ⟨{i},by decide⟩ = true := by decide +kernel\n"for x in ("A","C")))
        n=f"ERK10Q3TowerCheck{d}Primitive"
        deps.append(n)
        if d<8:
            emit(n,["ERK10Q3TowerData"],f"theorem chk_primitive{d} : checkPrimitive packet {d} = true := by decide +kernel\n")
        else:
            names=[]
            for k in range(15):
                name=f"ERK10Q3TowerCheck8PrimitiveAt{k:02d}"
                names.append(name)
                piece=f"theorem chk_prim8_at{k} :\n"+\
                  f"    (scale (gDen packet 9) (primitive packet 8)) ({k} : Fin 15) =\n"+\
                  f"      combo packet 9 (primitive packet 8) ({k} : Fin 15) := by decide +kernel\n"
                emit(name,["ERK10Q3TowerData"],piece)
            s=f"theorem chk_primitive{d} : checkPrimitive packet {d} = true := by\n"+\
              "  apply List.all_eq_true.mpr\n  intro i _\n"+by_value("i",15,2)
            for k in range(15):
                s+=f"  · have hi : i=({k}:Fin 15) := Fin.ext h{k}\n    rw [hi]\n    exact decide_eq_true (chk_prim8_at{k})\n"
            emit(n,["ERK10Q3TowerData"]+names,s)
    for e in range(2,10-d):
        pfx=f"chk_product{d}_{e}"
        n=f"ERK10Q3TowerCheck{d}Product{e}"
        s=""
        if d<=5 and e<=5:
            for i in range(ranks[d]):
                s+=f"theorem {pfx}_{i} : ∀ j, checkProduct packet {d} {e} ⟨{i},by decide⟩ j = true := by decide +kernel\n"
            s+=f"theorem {pfx} : ∀ i j, checkProduct packet {d} {e} i j = true := by\n"+\
                "  intro i j\n"+cases("i",ranks[d],lambda i:f"{pfx}_{i}"," j")
        else:
            s+=f"theorem {pfx} : ∀ i j, checkProduct packet {d} {e} i j = true := by decide +kernel\n"
        deps.append(n);emit(n,["ERK10Q3TowerData"],s)
    s=""
    if d<9:
        for x in ("A","C"):
            s+=f"theorem chk_{x}{d} : ∀ i, check{x} packet {d} i = true := by\n"+\
                "  intro i\n"+cases("i",ranks[d],lambda i:f"chk_{x}{d}_{i}")
    for e in range(min(2,10-d)):
        s+=f"theorem chk_product{d}_{e} : ∀ i j, checkProduct packet {d} {e} i j = true := by decide +kernel\n"
    s+=f"theorem chk_silent{d} : ∀ i, checkSilent packet {d} i = true := by decide +kernel\n"
    emit(f"ERK10Q3TowerGrade{d}",["ERK10Q3TowerData"]+deps,s)
output=Path(sys.argv[2])
output.write_text("\n".join(plan+["ERK10Q3TowerReceipts"])+"\n")
print("remaining isolated checker modules",len(plan)+1)
