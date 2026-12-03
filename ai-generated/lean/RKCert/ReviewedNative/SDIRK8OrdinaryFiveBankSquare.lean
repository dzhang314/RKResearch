module

public import RKCert.ReviewedNative.SDIRK8FiveBankWindows
public import RKCert.ReviewedNative.SDIRK8OrdinaryShallowScale
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Square
open GradedPathHeight GradedPathHeight.Profile ShiftedWords Bilateral CubicReads FrontRead RearRead TwoSiteSquare
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

abbrev ordinaryY (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (g : K):=hop A g (shift A g)
abbrev earlyJet (F : Frame A b g) :=measured (early F) 1 (shift A g) (ordinaryY A g)

theorem ordinary_five_square (F : Frame A b g) (o : HasOrder 8 A b) (width : s+1≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {B : K} (law : Scale A g B) :
    gate (earlyJet F) g B (shift A g F.two) (shift A g F.three)=0 := by
  let h:=shift A g
  let Y:=ordinaryY A g
  let r:=early F
  obtain ⟨src,pair,sn⟩:=F.true_opening o width low nz hd short
  let W:=(forwardProfile short).front_window src pair sn.1 sn.2.1
  obtain ⟨hz,hu,hv,_,_⟩:=true_twin_opening short src pair F.distinct sn.1 sn.2.1
  obtain ⟨_,du,dv⟩:=window_scale W nz law hz hu hv
  have yz : Y F.z=0:=W.at0 _
  have yu : Y F.u=0:=by change hop A g (shift A g) F.u=0;rw [W.left,hz,mul_zero]
  have yv : Y F.v=0:=by change hop A g (shift A g) F.v=0;rw [W.right,hz,mul_zero]
  have defn (i) : D2 A i-kappa g (h i)=2*Y i:=by
    change D2 A i-(g^2+2*g*shift A g i-(shift A g i)^2)=2*(edgeMatrix A g *ᵥ shift A g) i
    linear_combination shifted_defect A g i
  have poly {i} (v : D2 A i=B) (y : Y i=0) : donor g B (h i)=0:=by
    have z:=defn i
    rw [v,y,mul_zero] at z
    unfold donor
    unfold kappa at z
    linear_combination z
  have n : F.two≠F.three:=by
    intro hit
    have t:=F.at2.2.1
    have v:=F.at3.2.1
    rw [hit] at t
    omega
  have pure : D2 A∈zeroSpace A 2:=monomialStageDefect_mem _ _
  have bp:=(bank_pay (g:=g) o (nodes A F.two) (nodes A F.five)).1 _ (zeroSpace_mul pure pure)
  apply gate_zero (q:=D2 A) n
  · intro i
    simpa only [Pi.one_apply,one_mul] using defn i
  · simpa only [row_apply,dotProduct,Pi.one_apply,mul_one,pow_two,Pi.mul_apply] using bp
  · intro i live nx ny
    rcases early_support F live with e|e|e|e|e
    · exact Or.inl (e ▸ hz)
    · exact Or.inr (e ▸ poly du yu)
    · exact Or.inr (e ▸ poly dv yv)
    · exact (nx e).elim
    · exact (ny e).elim
  · intro i nx ny
    by_cases z : r i=0
    · exact mul_eq_zero_of_left z _
    rcases early_support F z with e|e|e|e|e
    · exact mul_eq_zero_of_right _ (e ▸ yz)
    · exact mul_eq_zero_of_right _ (e ▸ yu)
    · exact mul_eq_zero_of_right _ (e ▸ yv)
    · exact (nx e).elim
    · exact (ny e).elim

end RKResearch.Certified.Graded.IntegralWord.Delayed.Square
