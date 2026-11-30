module
public import SDIRKSevenFourClockPureAGData
public import SDIRKSevenFourClockGZSound
public import SDIRKSevenHiddenSimpleSound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch RKResearch.Certified.Graded.SDIRKSeven.Border TowerVector
open scoped Matrix

noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic HiddenAlpha := hiddenAlphaArith
local instance : Arithmetic PureAG := pureAGArith
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

def pureAGRead (a v : K) (h : a^3-12*a^2+12*a+32=0) (j : rearGhostCubic v=0) :
    ProgramMap PureAG K :=
  vectorRead (hiddenARead a h) v hiddenAlphaZero (hiddenARead_zero a h) pureAGRel (by
    change ure (hiddenARead a h).f v [((-2:Int):HiddenAlpha),numR 1,numR 4]=v^3
    simp only [ure_cons,ProgramMap.int,ProgramMap.num,native_num]
    norm_num [ure]
    unfold rearGhostCubic at j
    linear_combination -j)

theorem pureAGRead_zero (a v : K) (h : a^3-12*a^2+12*a+32=0) (j : rearGhostCubic v=0)
    (w : PureAG) (e : pureAGZero w=true) : (pureAGRead a v h j).f w=0 := by
  change coeffEval (hiddenARead a h).f v w.val=0
  exact coeffEval_of_zero _ _ _ _ e (hiddenARead_zero a h)

theorem pureAGRead_a (a v : K) (h : a^3-12*a^2+12*a+32=0) (j : rearGhostCubic v=0) :
    (pureAGRead a v h j).f (gConst hiddenAlphaRoot)=a := by
  change ure (hiddenARead a h).f v [hiddenAlphaRoot]=a
  simp [ure,hiddenARead_root]

theorem pureAGRead_v (a v : K) (h : a^3-12*a^2+12*a+32=0) (j : rearGhostCubic v=0) :
    (pureAGRead a v h j).f pureAGRoot=v := by
  change ure (hiddenARead a h).f v [numR 0,numR 1]=v
  simp [ure,ProgramMap.num,native_num]

private theorem pureAG_diff_false {A : Type*} [Arithmetic A] (f : ProgramMap A K)
    {z a v U V : A} {n : Int} (hn : n≠0)
    (d : fourClockD (f.f z) (f.f v)=0)
    (q : causalQ (f.f z) (arithmeticCoeffs (f.f a/4)) (ghostCausalCoeffs (f.f v))=0)
    (p : f.f (fourClockPureAGDiff z a v U V n)=0) : False := by
  let H := ghostBank true a
  let K := simpleGBank v
  have hh (i : Fin 3) : f.f (H i)=128*arithmeticCoeffs (f.f a/4) i := ghostBank_read f true a i
  have kk (i : Fin 3) : f.f (K i)=2*ghostCausalCoeffs (f.f v) i := simpleRearBank_read f true v i
  have q0 : f.f (ghostPairTapeQ z H K)=0 := by
    rw [ghostPairTapeQ_read f z H K 128 2 _ _ hh kk,q,mul_zero]
  change f.f (U*fourClockDTape z v+V*ghostPairTapeQ z H K ⊖ (n:A))=0 at p
  simp only [subR,ProgramMap.add,ProgramMap.neg,ProgramMap.mul,ProgramMap.int,
    fourClockDTape_read,d,q0,mul_zero,zero_add,neg_eq_zero] at p
  exact (Int.cast_ne_zero.mpr hn) p

theorem no_four_clock_pure_AG_contacts (r : fourClockPureAGPass pureAGExact=true)
    {z u v : K} (j : rearGhostCubic v=0) (h : pureThirdPolynomial u=0)
    (d : fourClockD z v=0) (q : causalQ z (arithmeticCoeffs u) (ghostCausalCoeffs v)=0) : False := by
  let a := 4*u
  have ha : a^3-12*a^2+12*a+32=0 := by
    unfold pureThirdPolynomial at h
    dsimp [a]
    linear_combination (16:K)*h
  let f := pureAGRead a v ha j
  let g := coeffListMap f z
  let x : List PureAG := [numR 0,numR 1]
  let y : List PureAG := [gConst hiddenAlphaRoot]
  let w : List PureAG := [pureAGRoot]
  have xz : g.f x=z := ghostListRead_root f z
  have ya : g.f y/4=u := by
    have e : g.f y=a := (ghostListRead_const f z _).trans (pureAGRead_a a v ha j)
    rw [e]
    dsimp [a]
    ring
  have wv : g.f w=v := (ghostListRead_const f z _).trans (pureAGRead_v a v ha j)
  have read : g.f (fourClockPureAGDifference pureAGExact)=0 :=
    coeffEval_of_zero f.f z _ _ r (pureAGRead_zero a v ha j)
  refine pureAG_diff_false g (z:=x) (a:=y) (v:=w) (by decide) ?_ ?_ read
  · simpa only [xz,wv] using d
  · simpa only [xz,ya,wv] using q

end
end RKResearch.Certified.MixedResidue.AAFour

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem no_actual_four_live_pure_third_G_of_replay
    (r : fourClockPureAGPass pureAGExact=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (b5 : b 5=0) (pure : CubicPureAt A 2) : False := by
  obtain ⟨a,_,h⟩ := actual_hidden_third_arithmetic ho ha hd hγ pure
  have d := (actual_four_clock_rear_cuts ho ha hd hγ cap cover).1
  have j := (actual_terminal_ghost_phase ho ha hd hγ b5).cubic
  have p := actual_terminal_ghost_contacts ho ha hd hγ b5 true a.tapLive
  rw [A_causal_coeffs] at p
  exact no_four_clock_pure_AG_contacts r j h d p.nn

/-- A fully hidden terminal-ghost four-live-label candidate now has
exactly one literal four-ghost mask and genuine front A. This theorem
does not itself exclude that remaining mask. -/
theorem actual_hidden_four_live_G_mask_of_replays
    (rZ : fourClockGZPass fourClockGZExact=true) (rA : fourClockPureAGPass pureAGExact=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T)
    (hidden : zeroSpace A 3≤ghostSpace b) (b5 : b 5=0) :
    ghostSet b=({0,1,2,5}:Finset (Fin 8)) ∧ FrontArithmeticPhase γ A := by
  obtain ⟨b0,b1⟩ := both_front_ghosts_of_cubic_hidden ho ha hd hγ hidden
  have b2 : b 2=0 := by
    by_contra n
    exact no_actual_four_live_pure_third_G_of_replay rA ho ha hd hγ cap cover b5
      (fun x hx=>mem_ghostSpace.mp (hidden hx) 2 n)
  have tn : A 2 1≠0 := fun e=>no_actual_four_live_GZ_of_replay rZ ho ha hd hγ cap cover b5 e
  have a := (actual_front_phase ho ha hd hγ).resolve_left (fun e=>
    (div_ne_zero tn hγ) e.tapZero)
  have tot := ghosts_at_most_four ho ha (fun i=>hd i ▸ hγ)
  have s : ({0,1,2,5}:Finset (Fin 8))⊆ghostSet b := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    exacts [mem_ghostSet.mpr b0,mem_ghostSet.mpr b1,mem_ghostSet.mpr b2,mem_ghostSet.mpr b5]
  have c : ({0,1,2,5}:Finset (Fin 8)).card=4 := by decide
  exact ⟨(Finset.eq_of_subset_of_card_le s (c.symm ▸ tot)).symm,a⟩

#print axioms no_actual_four_live_pure_third_G_of_replay
#print axioms actual_hidden_four_live_G_mask_of_replays
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
