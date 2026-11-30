module
public import SDIRKSevenAASpectral101LargeParts
public import SDIRKSevenAASpectral101Quotient
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector (fill ure read_fill)

noncomputable section
set_option maxRecDepth 8192

local instance : Arithmetic Nat := mod101Scalar
local instance : Arithmetic Res101LargeV := res101Ops res101LargeEntry
abbrev WideRes := Res101 res101LargeEntry
local instance : Arithmetic WideRes := ringArith WideRes
abbrev wideRead := res101ReadVal res101LargeEntry
abbrev wideMap := res101Read res101LargeEntry

abbrev wideCache : List WideRes × WideRes := (res101LargeCached.1.map wideRead,wideRead res101LargeCached.2)

theorem wide_read_pad (a : Res101LargeV) : ure (fun n:Nat=>(n:WideRes)) (root101 res101LargeEntry)
    (fill a)=wideRead a := read_fill _ (by change ((0:Nat):WideRes)=0; simp) _ _

theorem wide_pad_eq (a b : Res101LargeV) (h : res101LargePadEq a b=true) : wideRead a=wideRead b := by
  have e := congrArg (ure (fun n:Nat=>(n:WideRes)) (root101 res101LargeEntry)) (beq_iff_eq.mp h)
  simpa only [wide_read_pad] using e

theorem wide_cache_eq (cert : res101LargeCacheCheck=true) : wideCache=
    powersWithNext (wideRead (res101Z res101LargeEntry)) (numR 1) 10 := by
  let ref := powersWithNext (res101Z res101LargeEntry) (numR 1) 10
  have c : (ref.1.map fill==res101LargeCached.1.map fill)=true ∧
      (fill ref.2==fill res101LargeCached.2)=true := by
    simpa only [res101LargeCacheCheck,Bool.and_eq_true] using cert
  let f := ure (fun n:Nat=>(n:WideRes)) (root101 res101LargeEntry)
  have p := congrArg (List.map f) (beq_iff_eq.mp c.1)
  simp only [List.map_map,Function.comp_def,f,wide_read_pad] at p
  have h := wide_pad_eq ref.2 res101LargeCached.2 c.2
  have eq0 := congrArg₂ (Prod.mk : List WideRes→WideRes→List WideRes×WideRes) p.symm h.symm
  have eq : wideCache=(ref.1.map wideRead,wideRead ref.2) := eq0
  have m := powersWithNext_map wideMap (res101Z res101LargeEntry) (numR 1) 10
  rw [ProgramMap.num] at m
  exact eq.trans m

theorem wide_norm_front (cache : res101LargeCacheCheck=true) (f : res101LargeFront=true) :
    wideRead (res101F res101LargeEntry)=0 := by
  have use : wideRead res101LargeFRead=0 := res101Zeros_sound res101LargeEntry res101LargeFRead f
  have read (a : List Res101LargeV × Res101LargeV) :
      wideRead (blockedTape primaryFCoeffs 30 4 (res101S res101LargeEntry) (res101Z res101LargeEntry) a)=
        blockedTape primaryFCoeffs 30 4 (wideRead (res101S res101LargeEntry))
          (wideRead (res101Z res101LargeEntry)) (a.1.map wideRead,wideRead a.2) :=
    blockedTape_map wideMap primaryFCoeffs 30 4 0 (res101S res101LargeEntry) a.1 a.2
  have e := read res101LargeCached
  change wideRead res101LargeFRead=_ at e
  rw [e,show (res101LargeCached.1.map wideRead,wideRead res101LargeCached.2)=wideCache from rfl,
    wide_cache_eq cache] at use
  exact (blockedTape_cached_map wideMap primaryFCoeffs 30 4 (res101S res101LargeEntry)
    (res101Z res101LargeEntry)).trans use

def wideHgroup (off n : Nat) : WideRes :=
  groupHorner (fun j=>if j≤92 then horner (wideRead (res101S res101LargeEntry)) (jetColumn secondaryHCoeffs j) else numR 0)
    wideCache.1 wideCache.2 10 off n

theorem wide_large_block (off : Nat) : wideRead (res101LargeBlock off)=wideHgroup off 5 :=
  blockedTape_map wideMap secondaryHCoeffs 92 5 off (res101S res101LargeEntry)
    res101LargeCached.1 res101LargeCached.2

theorem wide_norm_rear (cc : res101LargeCacheCheck=true) (lo : res101LargeRearLow=true)
    (hi : res101LargeRearHigh=true) (comb : res101LargeRearCombine=true) :
    wideRead (res101H res101LargeEntry)=0 := by
  have hL := wide_pad_eq (res101LargeBlock 0) (res101Packed 11) lo
  have hH := wide_pad_eq (res101LargeBlock 50) (res101Packed 12) hi
  have comp : wideRead (res101Packed 11+(res101LargeCached.2⇈5)*res101Packed 12)=0 :=
    res101Zeros_sound res101LargeEntry (res101Packed 11+(res101LargeCached.2⇈5)*res101Packed 12) comb
  have e1 : wideRead (res101Packed 11+(res101LargeCached.2⇈5)*res101Packed 12)=
      wideRead (res101Packed 11)+wideRead ((res101LargeCached.2⇈5)*res101Packed 12) := wideMap.add _ _
  have e2 : wideRead ((res101LargeCached.2⇈5)*res101Packed 12)=
      wideRead (res101LargeCached.2⇈5)*wideRead (res101Packed 12) := wideMap.mul _ _
  have e3 : wideRead (res101LargeCached.2⇈5)=wideCache.2^5 := (wideMap.power _ _).trans (native_pow _ _)
  rw [e1,e2,e3] at comp
  have e0 : wideRead (res101H res101LargeEntry)=wideHgroup 0 10 := by
    unfold wideHgroup
    rw [wide_cache_eq cc]
    exact blockedTape_cached_map wideMap secondaryHCoeffs 92 10 (res101S res101LargeEntry) (res101Z res101LargeEntry)
  have split : wideHgroup 0 10=wideHgroup 0 5+wideCache.2^5*wideHgroup 50 5 := groupHorner_append _ _ _ 10 0 5 5
  rw [e0,split,←wide_large_block 0,←wide_large_block 50,hL,hH]
  exact comp

theorem res101Wide_sound (replay : res101WidePassed=true) :
    (wideRead (res101F res101LargeEntry)=0 ∧ wideRead (res101H res101LargeEntry)=0) ∧
    res101UnitChecks (res101Group0++res101Group1) res101LargeEntry=true := by
  simp only [res101WidePassed,Bool.and_eq_true] at replay
  exact ⟨⟨wide_norm_front replay.1.1.1.1.1 replay.1.1.1.1.2,
    wide_norm_rear replay.1.1.1.1.1 replay.1.1.1.2 replay.1.1.2 replay.1.2⟩,replay.2⟩

#print axioms res101Wide_sound

end
end RKResearch.Certified.MixedResidue.AAFour
end
