module

public import ERK12WidthEighteenCyclicRankTwoDormantPorts
public import RKQuietLivingQuarticScalarExit

import Mathlib.Tactic.Ring

@[expose] public section

/-! # No quartic trace for the original quiet living origin at head length two -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.Endpoint
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The genuine length-two common cyclic frame in a characteristic-zero
field cannot have a quiet living physical origin and a quartic scalar
trace. This conditional statement leaves a cubic trace to be excluded. -/
theorem CyclicActualHeadFrame.rank_two_quiet_living_quartic_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b 2 U w) (living : b 0≠0) (quiet : firstSeed A b 0=0)
    {R H : K[X]} (T : CyclicPaidQuarticHead A b w R H) (quartic : R.natDegree=4) : False := by
  obtain ⟨i,j,_,_,_,nx,ny,ne,clock,forward,backward⟩ :=
    M.rank_two_quiet_living_dormant_ports strict ho f6 nonaligned noEigen escape living quiet T
  let x := nodes A i
  let y := nodes A j
  let D := originalCyclicDormantClocks A b
  have xNot : x∉({y}:Finset K) := by simpa only [Finset.mem_singleton] using ne
  have zNot : (0:K)∉({x,y}:Finset K) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨nx.symm,ny.symm⟩
  have hull : nodalHull D=X*(X-C x)*(X-C y) := by
    change D={0,x,y} at clock
    rw [clock,nodalHull,Finset.prod_insert zNot,Finset.prod_insert xNot,Finset.prod_singleton]
    simp only [map_zero,sub_zero,mul_assoc]
  have size : D.card=3 := M.rank_two_dormant_clocks_three strict ho f6 nonaligned noEigen
    escape (Or.inl living)
  refine QuietLivingQuartic.quiet_living_quartic_scalar_false x y nx quartic ?_ forward backward
  intro k
  have z : X^(1+k.val)*(R*(X-C x)*(X-C y))=X^k.val*(R*nodalHull D) := by
    rw [hull,pow_add,pow_one]
    ring
  rw [z]
  exact T.dormant_hull_moments ho k.val (by rw [size]; have hk:=k.isLt; omega)

#print axioms CyclicActualHeadFrame.rank_two_quiet_living_quartic_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
