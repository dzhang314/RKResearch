module

public import RKCert.ReviewedNative.FiniteBranchNewtonTail
public import RKCert.ReviewedNative.FiniteBranchPaddedResultant
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetTerminalFit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3PerturbedOriginal
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Two roots with distinct residues give a partial padded
resultant floor. The remaining factor is not split, and its
degree can drop without changing the padded dimensions. -/
namespace RKResearch.Certified.FiniteBranchSeparation
open Polynomial

variable {K : Type*} [Field K]

theorem fixed_padded_resultant_floor_of_two_residue_roots (P I : (K[X])[X])
    (m n L e₀ e₁ : ℕ) (r₀ r₁ : K[X]) (two : 2≤m)
    (degP : P.natDegree≤m) (degI : I.natDegree≤n)
    (distinct : r₀.coeff 0≠r₁.coeff 0)
    (root₀ : (X:K[X])^L∣P.eval r₀) (root₁ : (X:K[X])^L∣P.eval r₁)
    (tail₀ : (X:K[X])^e₀∣I.eval r₀) (tail₁ : (X:K[X])^e₁∣I.eval r₁)
    (enough : L≤e₀+e₁) :
    (X:K[X])^L∣P.resultant I m n := by
  let A : (K[X])[X]:=X-C r₀
  let B : (K[X])[X]:=X-C r₁
  let M:=A*B
  let Q:=P /ₘ M
  let rem:=P %ₘ M
  have aMonic : A.Monic := monic_X_sub_C r₀
  have bMonic : B.Monic := monic_X_sub_C r₁
  have monic : M.Monic := aMonic.mul bMonic
  have mad : M.natDegree=A.natDegree+B.natDegree := natDegree_mul aMonic.ne_zero bMonic.ne_zero
  have mdeg : M.natDegree=2 := by
    rw [mad]
    change (X-C r₀ : (K[X])[X]).natDegree+(X-C r₁ : (K[X])[X]).natDegree=2
    rw [natDegree_X_sub_C,natDegree_X_sub_C]
  have form : rem+M*Q=P := modByMonic_add_div P M
  have remDegree : rem.degree < (2 : WithBot ℕ) := by
    have h : rem.degree < M.degree := degree_modByMonic_lt P monic
    rwa [degree_eq_natDegree monic.ne_zero,mdeg] at h
  have m₀ : M.eval r₀=0 := by
    simp only [M,A,B,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]
  have m₁ : M.eval r₁=0 := by
    simp only [M,A,B,eval_mul,eval_sub,eval_X,eval_C,sub_self,mul_zero]
  have atRoot (r : K[X]) (h : M.eval r=0) : rem.eval r=P.eval r := by
    simpa only [eval_add,eval_mul,h,zero_mul,add_zero] using congrArg (fun U : (K[X])[X]=>U.eval r) form
  have sep : ([r₀,r₁] : List K[X]).Pairwise (BoundedSeparation 0) := by
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
    intro r hr
    have he : r=r₁ := List.mem_singleton.mp hr
    subst r
    refine ⟨0,le_rfl,r₁-r₀,by simp only [pow_zero,one_mul],?_⟩
    rw [coeff_sub]
    exact sub_ne_zero.mpr distinct.symm
  have remFit : C ((X:K[X])^L)∣rem := by
    refine C_X_pow_dvd_of_bounded_separated_evals 0 L [r₀,r₁] rem sep remDegree ?_
    intro r hr
    simp only [Nat.mul_zero,Nat.add_zero]
    rcases List.mem_cons.mp hr with he|he
    · subst r
      rw [atRoot _ m₀]
      exact root₀
    · have hr₁ : r=r₁ := List.mem_singleton.mp he
      subst r
      rw [atRoot _ m₁]
      exact root₁
  have diff : P-M*Q=rem := by
    calc
      _=(rem+M*Q)-M*Q := congrArg (fun U : (K[X])[X]=>U-M*Q) form.symm
      _=_ := add_sub_cancel_right rem (M*Q)
  have compare := fixed_padded_resultant_congr P (M*Q) I m n L
    (show C ((X:K[X])^L)∣P-M*Q by rw [diff]; exact remFit)
  have pair : (X:K[X])^L∣I.eval r₀*I.eval r₁ := by
    apply dvd_trans (pow_dvd_pow (X:K[X]) enough)
    rw [pow_add]
    exact mul_dvd_mul tail₀ tail₁
  have rm : M.resultant I M.natDegree n=I.eval r₀*I.eval r₁ := by
    calc
      _=A.resultant I A.natDegree n*B.resultant I B.natDegree n := by
        rw [mad]
        exact resultant_mul_left A B I n degI
      _=_ := by
        simp only [A,B,natDegree_X_sub_C,resultant_X_sub_C_left I n _ degI]
  let d:=M.natDegree+Q.natDegree
  have qdeg : Q.natDegree=P.natDegree-2 := by
    change (P /ₘ M).natDegree=P.natDegree-2
    rw [natDegree_divByMonic P monic,mdeg]
  have cap : d≤m := by
    dsimp only [d]
    rw [mdeg,qdeg]
    omega
  have basic : (X:K[X])^L∣(M*Q).resultant I d n := by
    change (X:K[X])^L∣(M*Q).resultant I (M.natDegree+Q.natDegree) n
    rw [resultant_mul_left M Q I n degI,rm]
    exact dvd_mul_of_dvd_left pair _
  have pad : (M*Q).resultant I m n=
      (-1:K[X])^(n*(m-d))*(I.coeff n)^(m-d)*(M*Q).resultant I d n := by
    calc
      _=(M*Q).resultant I (d+(m-d)) n :=
        congrArg (fun i : ℕ=>(M*Q).resultant I i n) (Nat.add_sub_of_le cap).symm
      _=_ := resultant_add_left_deg (M*Q) I d n (m-d) natDegree_mul_le
  have split : (X:K[X])^L∣(M*Q).resultant I m n := by
    rw [pad]
    exact dvd_mul_of_dvd_right basic _
  simpa only [sub_add_cancel] using dvd_add compare split

end RKResearch.Certified.FiniteBranchSeparation

/-! Consume the actual simple cubic face and literal clock jet.
Only one root over each quadratic centre is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open RKResearch.Certified.FiniteBranchSeparation
  (finite_face_derivative_read finite_branch_root_and_order_of_open_tail
    fixed_padded_resultant_floor_of_two_residue_roots)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_simple_finite_branch (a b : K) (ha : a^2=2) (hb : b^2=3) (N : ℕ) :
    ∃ r : K[X], r.coeff 0=(3+b)/2 ∧
      (X:K[X])^19∣r-quadraticJetCentre b (quadraticLiteralJet a b) ∧
      (X:K[X])^N∣(archiveOppositeS (X:K[X]) (C (1+a))).eval r ∧
      (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval r := by
  let S:=archiveOppositeS (X:K[X]) (C (1+a))
  let I:=archiveOppositeI3 (X:K[X]) (C (1+a))
  let seed : K[X]:=C ((3+b)/2)
  let jet:=quadraticLiteralJet a b
  obtain ⟨F,factor,_,_,simple⟩:=actual_quadratic_clock_crossed_face a b ha hb
  have gate : S.comp (C seed+C ((X:K[X])^1)*X)=C ((X:K[X])^3)*F := by
    simpa only [S,seed,quadraticClockChart,pow_one] using factor
  have fit : (X:K[X])^18∣F.eval jet := actual_quadratic_W0_clock_jet_checked a b ha hb F factor
  have jet₀ : jet.coeff 0=quadraticSimpleOrdinate b := quadratic_literal_jet_coeff_zero a b ha hb
  have e := finite_face_derivative_read F (F.map (evalRingHom (0:K))) jet
    (quadraticSimpleOrdinate b) rfl jet₀
  have drv : (F.derivative.eval jet).coeff 0≠0 := by rw [e]; exact simple
  have tail : C ((X:K[X])^46)∣I.comp (C (seed+(X:K[X])^1*jet)+C ((X:K[X])^(1+18))*X) := by
    simpa only [I,seed,jet,pow_one,quadraticJetCentre] using actual_quadratic_I3_universal_open_tail a b ha hb
  obtain ⟨B,hB⟩:=tail
  obtain ⟨r,hclose,hroot,hinc⟩:=finite_branch_root_and_order_of_open_tail S I F B seed jet
    1 18 3 46 N (by decide) gate fit drv hB
  have close : (X:K[X])^19∣r-quadraticJetCentre b (quadraticLiteralJet a b) := by
    simpa only [seed,jet,pow_one,quadraticJetCentre] using hclose
  have ct : (quadraticJetCentre b (quadraticLiteralJet a b)).coeff 0=(3+b)/2 := by
    simp only [quadraticJetCentre,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
  have head := X_pow_dvd_iff.mp close 0 (by decide : (0:ℕ)<19)
  rw [coeff_sub,ct] at head
  exact ⟨r,sub_eq_zero.mp head,close,hroot,hinc⟩

theorem actual_quadratic_simple_pair_resultant_floor (a b : K) (ha : a^2=2) (hb : b^2=3)
    (degS : (archiveOppositeS (X:K[X]) (C (1+a))).natDegree≤18)
    (degI : (archiveOppositeI3 (X:K[X]) (C (1+a))).natDegree≤252) :
    (X:K[X])^92∣(archiveOppositeS (X:K[X]) (C (1+a))).resultant
      (archiveOppositeI3 (X:K[X]) (C (1+a))) 18 252 := by
  have hb' : (-b)^2=3 := by simpa only [neg_sq] using hb
  obtain ⟨r₀,c₀,_,p₀,i₀⟩:=actual_quadratic_simple_finite_branch a b ha hb 92
  obtain ⟨r₁,c₁,_,p₁,i₁⟩:=actual_quadratic_simple_finite_branch a (-b) ha hb' 92
  have b0 : b≠0 := by
    intro h
    rw [h] at hb
    norm_num at hb
  have distinct : r₀.coeff 0≠r₁.coeff 0 := by
    rw [c₀,c₁]
    intro h
    apply b0
    linear_combination h
  exact fixed_padded_resultant_floor_of_two_residue_roots _ _ 18 252 92 46 46 r₀ r₁
    (by decide) degS degI distinct p₀ p₁ i₀ i₁ (by decide)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
