module
public import RKCert.ReviewedNative.Chronological.RationalWeightedRank
public import RKCert.ReviewedNative.Chronological.DenseReflectedAppend

@[expose] public section
namespace RKResearch.Certified.Graded.DenseLift

open Polynomial Matrix SquareCircuit
open scoped Polynomial Matrix
noncomputable section

theorem exists_fin_rational_weighted_circuit (N w d : ℕ) (hw : 0<w) (hd : 0<d)
    (budget : N+w+d≤triangularWidth d+2) :
    let q := (w+2*d-1)*d
    ∃ clock : Fin q→ℚ, ∃ B : Matrix (Fin q) (Fin q) ℚ, ERK B ∧
      ∃ E : ℚ[X] →ₗ[ℚ] (Fin q→ℚ), ∃ D : (Fin q→ℚ)→ₗ[ℚ] ℚ[X],
        ∀ G : ℚ[X], G.natDegree<N → ∀ bs : List Bool, bs.length<w →
          D (matrixWord (diagonal clock) B bs (E G))=modelWord primitive (fun P=>X*P) bs G := by
  have hb : N+(w+2*d-1)≤triangularWidth d+d+1 := by omega
  have hwindow : w+2*d-1=w-1+2*d := by omega
  obtain ⟨x,hx,B,hB,E,D,h⟩ := exists_rational_weighted_circuit (W:=w+2*d-1)
    (N:=N) (n:=w-1) hd hb hwindow
  let e := (coordFin (w+2*d-1) d).symm
  let L := LinearEquiv.funCongrLeft ℚ ℚ e
  refine ⟨x∘e,B.submatrix e e,?_,L.toLinearMap.comp E,D.comp L.symm.toLinearMap,?_⟩
  · intro i j hij
    apply hB
    by_contra hn
    have hh := coordFin_strictMono (w+2*d-1) d (lt_of_not_ge hn)
    have hhh : j < i := by simpa only [e,Equiv.apply_symm_apply] using hh
    exact (not_lt_of_ge hij) hhh
  · intro G hG bs hbs
    change D (L.symm (matrixWord (diagonal (x∘e)) (B.submatrix e e) bs (E G∘e)))=_
    rw [← pull_diagonal,pull_matrixWord]
    have he (v : Coord (w+2*d-1) d→ℚ) : L.symm (v∘e)=v := by
      funext i
      simp [L,LinearEquiv.funCongrLeft]
    rw [he]
    exact h G hG bs (by omega)

/-- Reuse the real scheduling dimension at twice the polynomial budget. -/
def rationalDimension (n w : ℕ) : ℕ := denseDimension (2*n) (2*w)

theorem rationalDimension_budget (n w : ℕ) :
    0<rationalDimension n w ∧ n+1+w+rationalDimension n w≤triangularWidth (rationalDimension n w)+2 := by
  have h := denseDimension_budget (2*n) (2*w)
  let d := rationalDimension n w
  change 0<d ∧ n+1+w+d≤d*(d+1)/2+2
  have h' : 2*n+1+2*w+d≤d*d+2 := h.2.2
  rw [Nat.mul_add,mul_one]
  exact ⟨by exact lt_of_lt_of_le (by decide : 0<2) h.1,by omega⟩

theorem validRationalDense_lift {s k m d : ℕ} (A : Matrix (Fin s) (Fin s) ℚ)
    (b : Fin s→ℚ[X]) (h : ValidDense k A b) (hk : k+2≤m) (hcut : m≤2*k+2)
    (hd : 0<d) (budget : m+1+(m-(k+1))+d≤triangularWidth d+2) :
    let q := (m-(k+1)+2*d-1)*d
    ∃ A' : Matrix (Fin (s+m+q)) (Fin (s+m+q)) ℚ, ∃ b', ValidDense m A' b' := by
  obtain ⟨clock,B,hB,E,D,hc⟩ := exists_fin_rational_weighted_circuit
    (m+1) (m-(k+1)) d (by omega) hd budget
  exact validDense_append A b h (by omega) hcut clock B hB E D hc

def rationalDenseLiftCost (n r : ℕ) : ℕ :=
  if r≤1 then n else n+(r-1+2*rationalDimension n (r-1)-1)*rationalDimension n (r-1)

def rationalDenseCost (n : ℕ) : ℕ :=
  if h : n=0 then 0 else rationalDenseCost (n-denseJump n)+rationalDenseLiftCost n (denseJump n)
termination_by n
decreasing_by have := denseJump_bounds n (by omega); omega

set_option maxHeartbeats 1000000 in
theorem exists_validRationalDense_cost (n : ℕ) : DenseExistsOver ℚ n (rationalDenseCost n) := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  by_cases hn : n=0
  · subst n
    have he : rationalDenseCost 0=0 := by rw [rationalDenseCost]; simp
    exact DenseExistsOver.cast (show DenseExistsOver ℚ 0 0 from ⟨0,0,validDense_zero⟩) rfl he.symm
  · let r := denseJump n
    let k := n-r
    have hb := denseJump_bounds n (by omega)
    have hr : 1≤r := hb.1
    have hrn : r≤n := hb.2.1
    have hcut : n≤2*k+2 := hb.2.2
    have hkn : k<n := by dsimp [k]; omega
    obtain ⟨A,b,h⟩ := ih k hkn
    have hcost : rationalDenseCost n=rationalDenseCost k+rationalDenseLiftCost n r := by
      conv_lhs => rw [rationalDenseCost]
      simp only [hn,dite_false,ite_false] <;> rfl
    by_cases h1 : r≤1
    · have he : k+1=n := by dsimp [k]; omega
      apply DenseExistsOver.cast (validDense_step A b h) he
      rw [hcost,rationalDenseLiftCost,if_pos h1,he]
    · let d := rationalDimension n (r-1)
      have hd := rationalDimension_budget n (r-1)
      have he : n-(k+1)=r-1 := by dsimp [k]; omega
      have hbudget : n+1+(n-(k+1))+d≤triangularWidth d+2 := by rw [he]; exact hd.2
      have hkn2 : k+2≤n := by omega
      have h' : DenseExistsOver ℚ n (rationalDenseCost k+n+(n-(k+1)+2*d-1)*d) :=
        validRationalDense_lift A b h hkn2 hcut hd.1 hbudget
      apply DenseExistsOver.cast h' rfl
      rw [hcost,rationalDenseLiftCost,if_neg h1,he]
      simp only [d,add_assoc]

def rationalSharpCost (p : ℕ) : ℕ :=
  rationalDenseCost (p/2)+p+rationalDenseCost (p-p/2-1)

theorem exists_erk_rationalSharpCost (p : ℕ) :
    ∃ A : Matrix (Fin (rationalSharpCost p)) (Fin (rationalSharpCost p)) ℚ,
      ∃ b, ERK A ∧ HasOrder p A b := by
  by_cases hp : p=0
  · subst p
    have hc : rationalSharpCost 0=0 := by simp [rationalSharpCost,rationalDenseCost]
    refine ⟨0,0,?_,?_⟩
    · intro i j h
      omega
    · intro t ht
      have := t.order.pos
      omega
  · obtain ⟨A,b,hb⟩ := exists_validRationalDense_cost (p/2)
    obtain ⟨L,w,hw⟩ := exists_validRationalDense_cost (p-p/2-1)
    exact reflectedAppend_order (p:=p) (k:=p/2) (l:=p-p/2-1)
      (by omega) (by omega) (by omega) (by omega) A b hb L w hw

theorem exists_erk_rationalSharpCost_charZero {F : Type*} [Field F] [CharZero F] (p : ℕ) :
    ∃ A : Matrix (Fin (rationalSharpCost p)) (Fin (rationalSharpCost p)) F,
      ∃ b, ERK A ∧ HasOrder p A b := by
  obtain ⟨A,b,hA,hb⟩ := exists_erk_rationalSharpCost p
  let f : ℚ→+*F := Rat.castHom F
  refine ⟨A.map f,f∘b,?_,hb.map f⟩
  intro i j hij
  change f (A i j)=0
  rw [hA hij,map_zero]

end
end RKResearch.Certified.Graded.DenseLift
