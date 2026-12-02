module

public import RKCert.ReviewedNative.SDIRK8ResidualFactorGroups
public import RKCert.ReviewedNative.SDIRK8TrueCutProjection

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing RKCert.Portable.SDIRK8DepthSevenRealDiagonals ShiftedWords GradedPathHeight

inductive FactorGroup where
  | A | B | C | D
deriving DecidableEq

def familyGroup : FactorGroup→List ZP
  | .A => [d39,d42]
  | .B => [d81]
  | .C => [d24,d33]
  | .D => [d5,d7,d17,d28]

def groupExpr : FactorGroup→Expr
  | .A => groupA
  | .B => groupB
  | .C => groupC
  | .D => groupD

def layoutGroup : Layout→FactorGroup
  | ⟨1,2,3,4⟩ => .A
  | ⟨1,2,3,5⟩ => .A
  | ⟨1,2,3,6⟩ => .A
  | ⟨1,2,4,5⟩ => .B
  | ⟨1,2,4,6⟩ => .B
  | ⟨1,2,5,6⟩ => .C
  | ⟨1,3,4,5⟩ => .D
  | ⟨1,3,4,6⟩ => .D
  | ⟨1,3,5,6⟩ => .B
  | ⟨1,4,5,6⟩ => .A
  | ⟨2,3,4,5⟩ => .D
  | ⟨2,3,4,6⟩ => .D
  | ⟨2,3,5,6⟩ => .B
  | ⟨2,4,5,6⟩ => .A
  | ⟨3,4,5,6⟩ => .A
  | _ => .A

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem regular_factor (g : K) (c : FactorGroup) (live : Packing.read g (groupExpr c)≠0)
    {p : ZP} (m : p∈familyGroup c) : eval p g≠0 := by
  cases c with
  | A =>
    simp only [familyGroup,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    all_goals
      intro zero
      apply live
      simp only [groupExpr,groupA,Packing.read,zero,mul_zero,zero_mul]

  | B =>
    simp only [familyGroup,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl
    exact live

  | C =>
    simp only [familyGroup,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    all_goals
      intro zero
      apply live
      simp only [groupExpr,groupC,Packing.read,zero,mul_zero,zero_mul]

  | D =>
    simp only [familyGroup,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    all_goals
      intro zero
      apply live
      simp only [groupExpr,groupD,Packing.read,zero,mul_zero,zero_mul]

def inGroup (c : FactorGroup) (f : List (ZP×ℕ)) :=
  f.all fun t=>decide (t.1=fg ∨ t.1=fL ∨ t.1=d9 ∨ t.1∈familyGroup c)

theorem group_of_gate (g : K) (nz : g≠0) (tall : L g≠0)
    (unit : ℤ) (hu : unit≠0) (c : FactorGroup) (f : List (ZP×ℕ)) (ok : inGroup c f=true)
    (h : Packing.read g (gate unit f)=0) : eval d9 g=0 ∨ Packing.read g (groupExpr c)=0 := by
  by_contra! none
  change (unit:K)*Packing.read g (productE f)=0 at h
  have nonzero : (unit:K)≠0 := by exact_mod_cast hu
  refine (mul_ne_zero nonzero (productE_nonzero g f ?_)) h
  intro t mem
  have b:=of_decide_eq_true (List.all_eq_true.mp ok t mem)
  rcases b with e|e|e|m
  · rw [e,fg_eval];exact nz
  · rw [e,fL_eval];exact neg_ne_zero.mpr tall
  · rw [e];exact none.1
  · exact regular_factor g c none.2 m

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
