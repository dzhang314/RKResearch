module

public import RKCert.ReviewedNative.Chronological.AnchoredScalarCofactorExit
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial

/-- For the same primitive rank-one final profile, the literal
final pivot preserves all t witnesses at sample zero. This earns
one extra unit over the ordinary two-endpoint cofactor charge. -/
theorem shiftedChainPencil_scalar_cofactor_compensated_budget
    {K ι κ η : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {t g : ℕ}
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (ontoQ : Function.Surjective Q) (ontoG : Function.Surjective G)
    (rank : Fintype.card κ+g=Fintype.card ι) (t₀ : 0<t) (ends : t+Fintype.card η=g)
    (zero : t≤finrank K (T.ker ⊓ G.ker : Submodule K (ι → K))) :
    let A := shiftedChainPencil (t := t) Q T D G
    let τ := algebraMap K[X] (RatFunc K)
    t≤finrank K (affineLeading A shiftedChainVariableRows).mulVecLin.ker →
    ∀ (bad : Finset K) (v : (Fin (t+1) × ι) → RatFunc K) (p u : ι → K[X]) (j : ι),
      0∉bad →
      (∀ a∈bad, 2≤finrank K (A.map (evalRingHom a)).mulVecLin.ker) →
      p j≠0 →
      (A.map τ).mulVecLin v=0 →
      (∀ w∈(A.map τ).mulVecLin.ker, ∃ a : RatFunc K, w=a • v) →
      (∀ i, v (Fin.last t,i)=τ (p i)/τ (p j)) →
      (∑ i, u i*p i=1) →
      (p j).natDegree+bad.card+2*g+Fintype.card η*(g-1)≤Fintype.card ι+g*g := by
  intro A τ leading bad v p u j off high p0 vker line profile bezout
  have bound := shiftedChainPencil_scalar_cofactor_cost_with_final_pivots
    Q T D G ontoQ ontoG rank t₀ zero leading bad v p u j off high p0 vker line profile bezout
    (1 : K[X]) isCoprime_one_left (fun _ _ => isCoprime_one_left)
    (fun _ _ _ _ => one_dvd _)
  rw [natDegree_one,add_zero] at bound
  have hg : Fintype.card η*(g-1)+Fintype.card η=Fintype.card η*g := by
    calc
      _ = Fintype.card η*(g-1)+Fintype.card η*1 := by rw [Nat.mul_one]
      _ = Fintype.card η*((g-1)+1) := (Nat.mul_add _ _ _).symm
      _ = Fintype.card η*g := by rw [Nat.sub_add_cancel (by omega : 1≤g)]
  have mult : t*g+Fintype.card η*g=g*g := by rw [← Nat.add_mul,ends]
  omega

end RKResearch.Certified.Graded.Chronological
