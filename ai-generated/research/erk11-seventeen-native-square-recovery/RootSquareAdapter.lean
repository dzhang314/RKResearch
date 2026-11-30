module

public import Sharper
public import SquareRegisters

@[expose] public section

namespace ERK11Square
open ERKShort

/-- Every frozen checked opcode has its actual real semantics in the already
certified native root evaluator. No semantic assumption remains at that level. -/
theorem realRootReader (x : V8) : SquareSem (value x) Inv.inv where
  plus o a b h := by
    obtain ⟨_,ha,hb,hk,hl,hr⟩:=wire_decode h
    rw [value.eq_1 x o,hk,hl,hr]
    simp only [expr,dif_pos ha,dif_pos hb]
  times o a b h := by
    obtain ⟨_,ha,hb,hk,hl,hr⟩:=wire_decode h
    rw [value.eq_1 x o,hk,hl,hr]
    simp only [expr,dif_pos ha,dif_pos hb]
  negative o a h := by
    obtain ⟨_,ha,_,hk,hl,hr⟩:=wire_decode h
    rw [value.eq_1 x o,hk,hl,hr]
    simp only [expr,dif_pos ha]
  inverse o a h := by
    obtain ⟨_,ha,_,hk,hl,hr⟩:=wire_decode h
    rw [value.eq_1 x o,hk,hl,hr]
    simp only [expr,dif_pos ha]
  qone o h := by
    obtain ⟨_,hk,_,hq⟩:=qwire_decode h
    rw [value.eq_1 x o,hk]
    norm_num [expr,hq]
  qtwo o h := by
    obtain ⟨_,hk,_,hq⟩:=qwire_decode h
    rw [value.eq_1 x o,hk]
    norm_num [expr,hq]

noncomputable def rootValue := value rootPoint

theorem exactFinalResidual : rootValue 1303=0 := by
  have h:=congrFun rootPoint_spec.2 (7:Fin 8)
  change value rootPoint (shortOut[7]!)=0 at h
  simpa only [rootValue,rootOutput] using h

/-- The exact real zero is a zero of this literal denominator-cleared square
numerator, without any hypothesis. This is a scalar result about the frozen
construction root, not a claim about the remaining physical stage bindings. -/
theorem exactClearedSquare :
    (rootValue 1103+2*rootValue 1113*rootValue 1031-2*rootValue 1121*rootValue 1032)*
       (rootValue 1209*(rootValue 3-rootValue 7))*rootValue 1287
    +(rootValue 6)^2*rootValue 1252*rootValue 1287
    +(rootValue 1032)^2*(rootValue 1217*(1-rootValue 7))*
       (rootValue 1209*(rootValue 3-rootValue 7))=0 :=
  (rawSquare (realRootReader rootPoint)).symm.trans exactFinalResidual

#print axioms realRootReader
#print axioms exactClearedSquare

end ERK11Square

