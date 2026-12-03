module

public import RKCert.ReviewedNative.SDIRK8NineScalarShortPencil

@[expose] public section

/-! The lost-shift choices turn the true ordinary head into the first
or the zeroth monomial at the scalar-word level. This removes the two
head letters before calculating any polynomial coefficient. -/
namespace RKResearch.Certified.Graded.OrientedPencil
open GradedPathHeight ShiftedWords ShiftedWords.Mirror DepthEight.Accelerated CubicReads
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K]

theorem mono_one (g : K) (w : List (Letter K)) :
    oneRead g (g*1) w=g^4*model w 2 := by
  norm_num [oneRead,frontMark,twiceHop,slope,feedCoefficient,model]
  ring

theorem mono_two (g : K) (w : List (Letter K)) :
    oneRead g (g*2) w=(4*g^5)*model w 1 := by
  norm_num [oneRead,frontMark,twiceHop,slope,feedCoefficient,model]
  ring

def scaledEntry (g y : K) (n : ℕ) (i j : Fin 3) :=
  let w:=signature g (g+g*y) (g+2*(g*y)) i
  40320*(sign w*model (tail g j++reverse w) n)

omit [CharZero K] in
theorem pencil_scale (a : Fin 3→Fin 3→K) (z : K) :
    Profile.pencil3 (fun i j=>z*a i j)=z^3*Profile.pencil3 a := by
  unfold Profile.pencil3
  ring

omit [CharZero K] in
theorem scaled_vanishes (g t y k : K) (n : ℕ) (live : k≠0)
    (mono : ∀w,oneRead g t w=k*model w n) (lost : shortL g t (g*y)=0) :
    Profile.pencil3 (scaledEntry g y n)=0 := by
  let a : Fin 3→Fin 3→K:=fun i j=>
    let w:=signature g (g+g*y) (g+2*(g*y)) i
    sign w*model (tail g j++reverse w) n
  have read : entry g t (g*y)=fun i j=>k*a i j:=by
    funext i j
    dsimp only [entry,a]
    rw [mono]
    ring
  change Profile.pencil3 (entry g t (g*y))=0 at lost
  rw [read,pencil_scale] at lost
  have az:=(mul_eq_zero.mp lost).resolve_left (pow_ne_zero 3 live)
  change Profile.pencil3 (fun i j=>40320*a i j)=0
  rw [pencil_scale,az,mul_zero]

theorem gate_one (g y : K) (ng : g≠0) (lost : shortL g (g*1) (g*y)=0) :
    Profile.pencil3 (scaledEntry g y 2)=0 :=
  scaled_vanishes _ _ _ _ _ (pow_ne_zero 4 ng) (mono_one g) lost

theorem gate_two (g y : K) (ng : g≠0) (lost : shortL g (g*2) (g*y)=0) :
    Profile.pencil3 (scaledEntry g y 1)=0 :=
  scaled_vanishes _ _ _ _ _ (mul_ne_zero (by norm_num : (4:K)≠0) (pow_ne_zero 5 ng)) (mono_two g) lost

end RKResearch.Certified.Graded.OrientedPencil
