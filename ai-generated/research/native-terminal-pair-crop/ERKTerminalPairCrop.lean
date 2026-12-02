module

public import RKCert.ReviewedNative.ERK11PaidPrefixProfiles
public import RKCert.ReviewedNative.TerminalCapacity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Paid final-pair profile gives an ordinary order-(p−1) prefix -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree ERK11PaidPrefix
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K] {m p : ℕ}
variable {A : Matrix (Fin (m+2)) (Fin (m+2)) K} {b : Fin (m+2) → K}

/-- If the literal final clock is off one and the literal final weight
is active, any original vector supported on the last two stages and
paid in grade p−3, with a nonzero last entry, allows both actual last
weights to be cleared without losing ordinary order p−1. Neither
minimum ranks nor a numerical clock equality are assumed. -/
theorem paid_nonunit_terminal_pair_order_crop
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b) (enough : 3≤p)
    (live : b (Fin.last (m+1))≠0) (nonunit : reflectedClock A (Fin.last (m+1))≠0)
    {v : Fin (m+2) → K} (paid : v∈treeSpace A (p-3))
    (late : ∀ i : Fin (m+2), i.val<m → v i=0) (nv : v (Fin.last (m+1))≠0) :
    ∃ w : Fin m → K, HasOrder (p-1) (prefixMatrix A (by omega : m≤m+2)) w := by
  classical
  let t : Fin (m+2) := Fin.last (m+1)
  let a : Fin (m+2) := ⟨m,by omega⟩
  let r := firstSeed A b
  let Y := reflectedClock A
  have separate : a≠t := by intro h; have e := congrArg Fin.val h; change m=m+1 at e; omega
  have oneEarlier (i : Fin (m+2)) (it : i≠t) : i≤a := by
    change i.val≤m
    have i0 := i.isLt
    have i1 : i.val≠m+1 := fun e=>it (Fin.ext e)
    omega
  have before (i : Fin (m+2)) (ia : i≠a) (it : i≠t) : i.val<m := by
    have i0 := i.isLt
    have i1 : i.val≠m+1 := fun e=>it (Fin.ext e)
    have i2 : i.val≠m := fun e=>ia (Fin.ext e)
    omega
  have forms : v=v a • coordinate a+v t • coordinate t := by
    funext i
    by_cases ia : i=a
    · subst i
      simp [coordinate,separate]
    · by_cases it : i=t
      · subst i
        simp [coordinate,separate.symm]
      · simp [coordinate,ia,it,late i (before i ia it)]
  have rowform (w : Fin (m+2) → K) : row w v=v a*w a+v t*w t := by
    conv_lhs => rw [forms]
    simp only [map_add,map_smul,row_coordinate,smul_eq_mul]
  have cons : ∀ j : Fin (m+2),t<j → b j=0 :=
    fun j h=>False.elim ((not_lt_of_ge (Fin.le_last j)) h)
  have b0 : reflectedStageWeight A b 0=b := by funext i; simp [reflectedStageWeight]
  have t0 : (A.transpose *ᵥ b) t=0 := transpose_tail_zero strict cons le_rfl
  have rt : r t=-(b t*Y t) := by
    change reflectedStageRow A b 0 t=_
    rw [reflectedStageRow,b0]
    simp only [Nat.zero_add,Nat.cast_one,one_smul,Pi.sub_apply,t0,zero_sub,
      reflectedStageWeight,pow_one,Y]
  have rn : r t≠0 := by rw [rt,neg_ne_zero]; exact mul_ne_zero live nonunit
  have rpay : r∈annih (treeSpace A (p-2)) :=
    reflectedStageRow_annih ho (p-2) 0 (by omega)
  have vpay : v∈treeSpace A (p-2) := treeSpace_mono A (by omega) paid
  have r0 : v a*r a+v t*r t=0 := by rw [←rowform r]; exact mem_annih.mp rpay _ vpay
  have ca : v a≠0 := by
    intro z
    simp only [z,zero_mul,zero_add] at r0
    exact (mul_ne_zero nv rn) r0
  have marked : diag (nodes A) v∈treeSpace A (p-2) := by
    have h := diag_treeSpace A (p-3) paid
    change diag (nodes A) v ∈ treeSpace A (p-3+1) at h
    simpa only [show p-3+1=p-2 by omega] using h
  have r1 : v a*(nodes A a*r a)+v t*(nodes A t*r t)=0 := by
    have e := mem_annih.mp rpay _ marked
    rw [←row_diag] at e
    simpa only [rowform,diag_apply] using e
  have product : (v t*r t)*(nodes A t-nodes A a)=0 := by
    calc
      _ = (v a*(nodes A a*r a)+v t*(nodes A t*r t)) -
          nodes A a*(v a*r a+v t*r t) := by ring
      _ = 0 := by rw [r1,r0,mul_zero,sub_zero]
  have clock : nodes A t=nodes A a := sub_eq_zero.mp
    ((mul_eq_zero.mp product).resolve_left (mul_ne_zero nv rn))
  have yc : Y a=Y t := by simp only [Y,reflectedClock,Pi.sub_apply,Pi.one_apply,clock]
  have noFirst (i : Fin (m+2)) (it : i≠t) : mat A v i=0 := by
    change row (A i) v=0
    rw [rowform,strict _ _ (oneEarlier i it),strict _ _ (Fin.le_last i),
      mul_zero,mul_zero,add_zero]
  have noSecond : mat A (mat A v)=0 := by
    funext i
    change (∑ j : Fin (m+2),A i j*mat A v j)=0
    apply Finset.sum_eq_zero
    intro j _
    by_cases jt : j=t
    · subst j
      rw [strict _ _ (Fin.le_last i),zero_mul]
    · rw [noFirst j jt,mul_zero]
  have tap0 : tap A b 2 v=0 := by
    change row b (((mat A)^2) v)=0
    rw [pow_two,Module.End.mul_eq_comp,LinearMap.comp_apply,noSecond,map_zero]
  have probe0 : reflectedProbe A b 0 2 v=0 := by
    rw [reflectedProbe_factorial_tap ho 2 (p-3) v paid (by omega),tap0,mul_zero]
  have mass0 : row b v=0 := by
    change row (fun i => b i*(nodes A i)^0*(Y i)^2) v=0 at probe0
    rw [rowform] at probe0
    simp only [pow_zero,mul_one,yc] at probe0
    have fact : (Y t)^2 * row b v=0 := by
      rw [rowform]
      calc
        _ = v a*(b a*(Y t)^2)+v t*(b t*(Y t)^2) := by ring
        _ = 0 := probe0
    exact (mul_eq_zero.mp fact).resolve_left (pow_ne_zero _ nonunit)
  let h : K := b t/r t
  have fixT : h*r t=b t := div_mul_cancel₀ _ rn
  have fixA : h*r a=b a := by
    have bmass := mass0
    rw [rowform] at bmass
    have e : v a*(h*r a-b a)=0 := by
      calc
        _ = h*(v a*r a+v t*r t)-(v a*b a+v t*b t)+v t*(b t-h*r t) := by ring
        _ = 0 := by rw [r0,bmass,fixT]; simp
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ca)
  let w := b-h • r
  have hOrder : HasOrder (p-1) A w := by
    intro t ht
    have zer : r ⬝ᵥ Φ t A=0 := by
      simpa only [row_apply] using mem_annih.mp rpay _ (Φ_mem_treeSpace A t (by omega))
    change (t.factorial : K)*(w ⬝ᵥ Φ t A)=1
    rw [show w=b-h • r from rfl,sub_dotProduct,smul_dotProduct,zer,smul_zero,sub_zero]
    exact ho t (by omega)
  have strictTail : ∀ i : Fin (m+2), m ≤ i.val → w i=0 := by
    intro i hi
    by_cases ia : i=a
    · simp only [w,ia,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fixA,sub_self]
    · by_cases it : i=t
      · simp only [w,it,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fixT,sub_self]
      · exact False.elim ((not_lt_of_ge hi) (before i ia it))
  exact ⟨_,prefix_hasOrder_of_suffix_zero strict hOrder (by omega : m≤m+2) strictTail⟩

#print axioms paid_nonunit_terminal_pair_order_crop

end
end RKResearch.Certified.Graded.Reverse
