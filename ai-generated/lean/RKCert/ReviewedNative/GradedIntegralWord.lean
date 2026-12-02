module

public import RKCert.ReviewedNative.GradedCutSchedules
public import RKCert.ReviewedNative.SmallProjectiveCubicCut
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Integral evaluation of all normalized reads of at most seven slots.
No rational field operations are required when symbolic operands are
later specialized into a polynomial or a residue ring. -/
namespace RKResearch.Certified.Graded.IntegralWord
open ShiftedWords SmallProjectiveCubicCut

def mass (j : ℕ) : ℕ := 40320/j.factorial

theorem mass_step {j : ℕ} (hj : j≤7) : mass j=(j+1)*mass (j+1) := by
  have casesJ : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases casesJ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

variable {R S : Type*} [CommRing R] [CommRing S]

def affine : Option R → Option (Pair R)
  | none => none
  | some x => some ⟨x,1⟩

def flow (g : R) : List (Option (Pair R))→ℕ→R
  | [],j => (mass (j+1):R)
  | none::ws,j => flow g ws (j+1)-g*flow g ws j
  | some p::ws,j => (j+1:ℕ)*p.z*flow g ws (j+1)-p.x*flow g ws j

def mapOp (f : R→+*S) : Option (Pair R)→ Option (Pair S)
  | none => none
  | some ⟨x,z⟩ => some ⟨f x,f z⟩

theorem flow_map (f : R→+*S) (g : R) (w : List (Option (Pair R))) (j : ℕ) :
    f (flow g w j)=flow (f g) (w.map (mapOp f)) j := by
  induction w generalizing j with
  | nil => simp only [flow,map_natCast,List.map_nil]
  | cons o w ih =>
    cases o with
    | none => simp only [List.map_cons,mapOp,flow,map_sub,map_mul,ih]
    | some p =>
      obtain ⟨x,z⟩ := p
      simp only [List.map_cons,mapOp,flow,map_sub,map_mul,map_natCast,ih]

variable {K : Type*} [Field K] [CharZero K]

private theorem cast_step {j : ℕ} (hj : j≤7) :
    (mass j:K)=((j+1:ℕ):K)*(mass (j+1):K) := by exact_mod_cast mass_step hj

private theorem mass_div {j : ℕ} (hj : j≤7) (v : K) :
    (mass j:K)*(v/((j+1:ℕ):K))=(mass (j+1):K)*v := by
  have nz : ((j+1:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cast_step hj,div_eq_mul_inv]
  calc
    _=((mass (j+1):K)*v)*(((j+1:ℕ):K)*((j+1:ℕ):K)⁻¹) := by ring
    _=_ := by rw [mul_inv_cancel₀ nz,mul_one]

theorem flow_pays (g : K) (w : List (Option K)) (j : ℕ) (budget : j+w.length≤7) :
    flow g (w.map affine) j=(mass j:K)*model (w.map (markCode g)) (j+1) := by
  induction w generalizing j with
  | nil =>
    change (mass (j+1):K)=(mass j:K)*(1/((j+1:ℕ):K))
    simpa only [mul_one] using (mass_div (j:=j) (by simpa using budget) (1:K)).symm
  | cons op w ih =>
    have b0 : j+w.length≤7 := by simp only [List.length_cons] at budget;omega
    have b1 : (j+1)+w.length≤7 := by simp only [List.length_cons] at budget;omega
    have h0 := ih j b0
    have h1 := ih (j+1) b1
    cases op with
    | none =>
      simp only [List.map_cons,affine,flow,markCode,model,h0,h1,mul_sub]
      rw [mass_div (j:=j) (by omega)]
      ring
    | some z =>
      simp only [List.map_cons,affine,flow,markCode,model,h0,h1,mul_one,mul_sub]
      rw [cast_step (j:=j) (by omega)]
      ring

/-- The integral word and actual scaled read agree before introducing
any homogeneous-projective or determinant substitution. -/
theorem read_as_flow (g : K) (e l : List (ℕ×K)) :
    scaleRead 7 g e l=flow g ((word (markslots e l) 0 7).map affine) 0 := by
  simpa only [scaleRead,show mass 0=40320 by decide,Nat.cast_ofNat] using
    (flow_pays g (word (markslots e l) 0 7) 0 (by simp)).symm

end RKResearch.Certified.Graded.IntegralWord
