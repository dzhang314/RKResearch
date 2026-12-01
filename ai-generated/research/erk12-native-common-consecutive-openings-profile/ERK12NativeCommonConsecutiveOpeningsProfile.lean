module
public import ERK12NativeCommonPaidInverseClockCommute
public import ERK12NativeCommonUnshiftedFreePole
public import ERK12NativeCommonClockDeflation
public import ERKNativeAnchoredFixedProfilePole
public import ERK12NativeOneFreeLinearJacobiRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Inverse reads from two consecutive openings force the old
weight to be proportional to the fixed inverse-cardinal derivative
off the last free clock. The proportionality is determined on three
sites and continued to the fourth by the true degree-four commutator. -/
theorem consecutive_paid_inverse_reads_force_cardinal_profile
    (M : Finset K) (five : M.card=5) (model : ∀ x∈M,originalLobattoClockD x=0)
    (x0 : ∀ x∈M,x≠0)
    {γ α : K} (γM : γ∈M) (αM : α∈M) (apart : α≠γ)
    (z : K→K) (zn : ∀ x∈M,z x≠0) (f g e : K[X])
    (fd : f.natDegree≤5) (gd : g.natDegree≤5) (ed : e.natDegree≤5)
    (f0 : f.eval 0=0) (g0 : g.eval 0=0) (e0 : e.eval 0=0)
    (fRead : ∀ x∈M,(primitive f).eval x=z x)
    (og : ∀ x∈M,(primitive g).eval x=x*z x)
    (oe : ∀ x∈M,(primitive e).eval x=(if x=γ then 1 else 0))
    (A B E : K)
    (ifx : ∀ x∈M,x≠γ → f.eval x=A*z x)
    (igx : ∀ x∈M,x≠γ → g.eval x=B*z x)
    (iex : ∀ x∈M,x≠γ → x≠α → e.eval x=E*z x) :
    ∃ k : K,k≠0 ∧ ∀ x∈M,x≠γ →
      z x=k*(oneFreeBasisDerivative (finiteClockFactors (M.erase γ))).eval x := by
  let D := fixedCompletionD (K:=K)
  let S := M.erase γ
  let S3 := S.erase α
  let T := finiteClockFactors S
  let p := oneFreeBasisDerivative T
  have four : S.card=4 := by change (M.erase γ).card=4; rw [Finset.card_erase_of_mem γM,five]
  have αS : α∈S := Finset.mem_erase.mpr ⟨apart,αM⟩
  have three : S3.card=3 := by change (S.erase α).card=3; rw [Finset.card_erase_of_mem αS,four]
  have Td : T.natDegree=4 := (finite_clock_factors_degree S).trans four
  have drep : D=(X-C γ)*T := by
    have fr := fixed_completion_D_eq_grid_factors M five model
    have er := finite_clock_factors_insert S (Finset.notMem_erase γ M)
    have eq : insert γ S=M := Finset.insert_erase γM
    rw [eq] at er
    exact fr.trans er
  have root (x : K) (xm : x∈M) : D.eval x=0 :=
    (fixed_completion_D_is_original_root x).mpr (model x xm)
  have rootsT (x : K) (xm : x∈S) : T.eval x=0 := finite_clock_factors_eval_zero S xm
  obtain ⟨h,small,order⟩ := anchored_paid_inverse_clock_commutator M five x0 D
    fixed_completion_D_monic fixed_completion_D_degree root z f g fd gd f0 g0 fRead og
  have h0 : h≠0 := by
    intro zero
    have eq (x : K) (xs : x∈S) : B=x*A+1 := by
      obtain ⟨off,xm⟩ := Finset.mem_erase.mp xs
      have a := order x xm
      rw [ifx x xm off,igx x xm off,zero,zero_mul,sub_zero] at a
      have fa : (B-(x*A+1))*z x=0 := by linear_combination a
      exact sub_eq_zero.mp ((mul_eq_zero.mp fa).resolve_right (zn x xm))
    obtain ⟨x,xs⟩ := Finset.card_pos.mp (show 0<S.card by omega)
    obtain ⟨y,ys,neq⟩ := Finset.exists_mem_ne (show 1<S.card by omega) x
    have prod : (y-x)*A=0 := by linear_combination eq x xs-eq y ys
    have aa : A=0 := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr neq)
    have zeroNot : (0:K)∉S := fun hz=>x0 0 (Finset.mem_of_mem_erase hz) rfl
    have card : (insert (0:K) S).card=5 := by rw [Finset.card_insert_of_notMem zeroNot,four]
    have nf : f=0 := by
      apply equal_poly_of_natDegree_lt_finite_grid (insert 0 S) ((small zero).trans_lt (by omega))
        (by rw [natDegree_zero,card]; decide)
      intro v hV
      rcases Finset.mem_insert.mp hV with rfl|hV
      · rw [f0,eval_zero]
      · obtain ⟨vγ,vm⟩ := Finset.mem_erase.mp hV
        rw [ifx v vm vγ,aa,zero_mul,eval_zero]
    have bad := fRead γ γM
    rw [nf,map_zero,eval_zero] at bad
    exact zn γ γM bad.symm
  let n := γ^2*T.eval γ
  have n0 : n≠0 := mul_ne_zero (pow_ne_zero _ (x0 γ γM))
    (finite_clock_factors_eval_nonzero S (Finset.notMem_erase γ M))
  let H := C n⁻¹*T
  have Hd : H.natDegree≤4 := (natDegree_C_mul_le _ _).trans Td.le
  have eReads (x : K) (xm : x∈M) : (primitive e).eval x=x^2*H.eval x := by
    rw [oe x xm]
    by_cases xg : x=γ
    · subst x
      rw [ite_eq_left rfl]
      simp only [H,eval_mul,eval_C]
      change 1=γ^2*(n⁻¹*T.eval γ)
      have vv : γ^2*(n⁻¹*T.eval γ)=n*n⁻¹ := by dsimp only [n]; ring
      rw [vv,mul_inv_cancel₀ n0]
    · rw [ite_eq_right xg]
      simp only [H,eval_mul,eval_C,rootsT x (Finset.mem_erase.mpr ⟨xg,xm⟩),mul_zero]
  have inv := paid_anchored_primitive_inverse_is_derivative M five x0 ed e0 Hd eReads
  have eEq : e=C n⁻¹*p := by
    rw [inv,show ((X:K[X])^2)*H=C n⁻¹*(((X:K[X])^2)*T) by dsimp only [H]; ring,derivative_C_mul] <;> rfl
  have pValue (x : K) (xs : x∈S) : p.eval x=x^2*T.derivative.eval x := by
    dsimp only [p,oneFreeBasisDerivative]
    rw [anchored_lift_derivative_eval,rootsT x xs,mul_zero,zero_add]
    ring
  have U (x : K) (xs : x∈S) :
      x^2*D.derivative.eval x=(x-γ)*p.eval x := by
    rw [pValue x xs,quartic_derivative_of_fixed_factor_at_root drep (rootsT x xs)]
    ring
  have aff (x : K) (xs : x∈S) :
      (1-B+x*A)*z x=h*(x-γ)*p.eval x := by
    obtain ⟨off,xm⟩ := Finset.mem_erase.mp xs
    have row := order x xm
    rw [ifx x xm off,igx x xm off,U x xs] at row
    linear_combination -row
  have ep (x : K) (xs : x∈S3) : p.eval x=(n*E)*z x := by
    obtain ⟨xα,ss⟩ := Finset.mem_erase.mp xs
    obtain ⟨xγ,xm⟩ := Finset.mem_erase.mp ss
    have h := iex x xm xγ xα
    rw [eEq,eval_mul,eval_C] at h
    change n⁻¹*p.eval x=E*z x at h
    calc
      p.eval x=(n*n⁻¹)*p.eval x := by rw [mul_inv_cancel₀ n0,one_mul]
      _ = n*(n⁻¹*p.eval x) := by rw [mul_assoc]
      _ = n*(E*z x) := congrArg (fun v : K=>n*v) h
      _ = (n*E)*z x := (mul_assoc n E (z x)).symm
  let L : K[X] := C (1-B)+C A*X
  let R : K[X] := C (h*(n*E))*(X-C γ)
  have Ld : L.natDegree≤1 := natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans (natDegree_X_le (R:=K)))
  have Rd : R.natDegree≤1 := (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
  have same : L=R := by
    apply equal_poly_of_natDegree_lt_finite_grid S3 (Ld.trans_lt (by omega)) (Rd.trans_lt (by omega))
    intro x xs
    have ss := Finset.mem_of_mem_erase xs
    have xm : x∈M := Finset.mem_of_mem_erase ss
    have row := aff x ss
    rw [ep x xs] at row
    simp only [L,R,eval_add,eval_mul,eval_C,eval_X,eval_sub]
    apply mul_right_cancel₀ (zn x xm)
    linear_combination row
  have eAll (x : K) (xs : x∈S) : p.eval x=(n*E)*z x := by
    have a := congrArg (fun p : K[X]=>p.eval x) same
    simp only [L,R,eval_add,eval_mul,eval_C,eval_X,eval_sub] at a
    have row := aff x xs
    have cancel : (h*(x-γ))*(p.eval x-(n*E)*z x)=0 := by
      linear_combination z x*a-row
    exact sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_left
      (mul_ne_zero h0 (sub_ne_zero.mpr (Finset.ne_of_mem_erase xs))))
  have ne : n*E≠0 := by
    intro e0
    obtain ⟨x,xs⟩ := Finset.card_pos.mp (show 0<S.card by omega)
    have xm := Finset.mem_of_mem_erase xs
    have x1 : x≠1 := by
      intro one
      have h := model x xm
      rw [one] at h
      norm_num [originalLobattoClockD] at h
    have nz := (one_free_unshifted_lift_pole_read (x0 γ γM) drep (rootsT x xs)
      (x0 x xm) x1 (Finset.ne_of_mem_erase xs)
      (fixed_completion_D_simple x (root x xm)) (fixed_completion_Jacobi_read x (root x xm))).1
    exact nz (by rw [eAll x xs,e0,zero_mul])
  refine ⟨(n*E)⁻¹,inv_ne_zero ne,fun x xm xγ=>?_⟩
  rw [eAll x (Finset.mem_erase.mpr ⟨xγ,xm⟩),←mul_assoc,inv_mul_cancel₀ ne,one_mul]

#print axioms consecutive_paid_inverse_reads_force_cardinal_profile
end
end RKResearch.Certified.Graded.ERK12
end
