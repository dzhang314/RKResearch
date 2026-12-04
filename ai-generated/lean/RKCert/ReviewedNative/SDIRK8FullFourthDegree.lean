module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningRawInput
import Mathlib.Tactic.ComputeDegree

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.FullFourth
open Polynomial Donor.Primitive
variable {K : Type*} [Field K]

theorem sector_degree (g u e q₁ q₂ : K) (p d : Fin 3→K) :
    (sector (C g) (C u) (C e) (C q₁) (C q₂) (fun i=>C (p i)) (fun i=>C (d i)) X).natDegree≤6 := by
  let y : K[X]:=C g*X
  let n : K[X]:=num (C u) (X-1)
  let v : K[X]:=den (C u) (X-1)
  have hn : n.natDegree≤3:=by unfold n num Donor.Primitive.B;compute_degree!
  have hv : v.natDegree≤1:=by unfold v den Donor.Primitive.B;compute_degree!
  have hc (a : K) : (C a).natDegree≤0:=by simp
  have hy : y.natDegree≤1:=natDegree_mul_le_of_le (hc _) (show (X:K[X]).natDegree≤1 by simp)
  have hpiece (k : K[X]) (k₀ : k.natDegree≤0) (m : ℕ) : (k*y^m).natDegree≤m:= by
    simpa only [Nat.zero_add,Nat.mul_one] using natDegree_mul_le_of_le k₀ (natDegree_pow_le_of_le m hy)
  have hL : (1-20*y+90*y^2-140*y^3+70*y^4).natDegree≤4 := natDegree_add_le_of_le
    (natDegree_sub_le_of_le (natDegree_add_le_of_le (natDegree_sub_le_of_le
      (show (1:K[X]).natDegree≤0 by simp)
      (show (20*y).natDegree≤1 by simpa only [pow_one] using hpiece (20:K[X]) (by simp) 1))
      (hpiece (90:K[X]) (by simp) 2)) (hpiece (140:K[X]) (by simp) 3)) (hpiece (70:K[X]) (by simp) 4)
  have hquad (a : Fin 3→K) : (C (a 0)+C (a 1)*y+C (a 2)*y^2).natDegree≤2:=
    natDegree_add_le_of_le (natDegree_add_le_of_le (hc _) (natDegree_mul_le_of_le (hc _) hy))
      (hpiece _ (hc _) 2)
  exact natDegree_add_le_of_le (natDegree_mul_le_of_le (hc q₁) (natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (hc e) hL) (natDegree_pow_le_of_le 2 hv))
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le hn hv) (hquad p))))
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le (hc q₂) hn) (natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (hquad d) hv) (natDegree_mul_le_of_le (hc e) hn)))

theorem raw_degree (g u v : K) : (raw g u v).natDegree≤6 := by
  let f:=IntegerPolyRootReplay.DiagonalGrid.read g u v
  exact sector_degree g u (f (Expressions.massF Expressions.diagonal .u)) (f qF₁) (f qF₂)
    (fun i=>f (Expressions.pF false Expressions.diagonal .u i))
    (fun i=>f (Expressions.dF false Expressions.diagonal .u i))

end RKResearch.Certified.Graded.DepthNine.Legendre.FullFourth
