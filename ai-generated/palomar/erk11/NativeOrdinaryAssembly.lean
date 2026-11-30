module

public import LeakEndCross
public import ReviewedEndpoint

@[expose] public section

namespace ERKPhysical.NativeOrdinary
open RKResearch ERKEndpoint ERKEndpoint.Reviewed NativeScalar FinalQuadratic Leak Finset
open scoped Matrix
set_option maxRecDepth 125000
set_option maxHeartbeats 0

abbrev Active := { i : Fin 17 // eligible i }
noncomputable def subB : Active→ℝ := fun i=>b i.val
noncomputable def subP : Active→ℝ := fun i=>p i.val
noncomputable def subC : Active→ℝ := fun i=>clock i.val
noncomputable def subH : Active→ℝ := fun i=>endH i.val

private theorem oldPZeroAddr : ∀ i : Fin 17, 0 < i.val → i.val < 6 → pids[i.val]! = zeroId :=
  by decide +kernel

private theorem bInactive (i : Fin 17) (hi : ¬ eligible i) : b i=0 := by
  unfold eligible at hi
  exact rough_b_zero i (by omega) (by omega)

private theorem pInactive (i : Fin 17) (hi : ¬ eligible i) : p i=0 := by
  unfold eligible at hi
  change v (pids[i.val]!)=0
  rw [oldPZeroAddr i (by omega) (by omega),zero_V]

private theorem cutRead (w f : Fin 17→ℝ) (h : ∀ i,¬eligible i→w i=0) :
    w ⬝ᵥ f=weighted (fun i:Active=>w i.val) (fun i=>f i.val) := by
  let s := (Finset.univ : Finset (Fin 17)).filter eligible
  have h₀ : ∀ i∈(univ:Finset (Fin 17)),i∉s→w i*f i=0 := by
    intro i _ hn
    have hi : ¬eligible i := by simpa [s] using hn
    rw [h i hi,zero_mul]
  change (∑ i:Fin 17,w i*f i)=∑ i:Active,w i.val*f i.val
  rw [←Finset.sum_subset (Finset.subset_univ s) h₀]
  exact Finset.sum_subtype s (fun i=>by simp [s]) (fun i=>w i*f i)

theorem full_primitive_adjoint (t : FiniteRootedTree) :
    ∑ i:Fin 17,b i*incoming A i t =
      ((t.order:ℕ):ℝ)*∑ i:Fin 17,p i*Reviewed.norm A t i := by
  have a :
      (∑ i:Fin 17,b i*(A *ᵥ Φ t A) i)=∑ i:Fin 17,p i*Φ t A i := by
    change b ⬝ᵥ (A *ᵥ Φ t A)=p ⬝ᵥ Φ t A
    rw [Matrix.dotProduct_mulVec,ordinary_adjoint]
  have L :
      (∑ i:Fin 17,b i*incoming A i t)=
        ((t.factorial:ℕ):ℝ)*∑ i:Fin 17,b i*(A*ᵥΦ t A) i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold incoming
    ring
  rw [L,a]
  simp only [FiniteRootedTree.factorial,PNat.mul_coe,Nat.cast_mul,mul_assoc,
    Finset.mul_sum,Reviewed.norm]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exactly the still-needed old rooted data. These are all real physical
reads; there is no premise asking for any ordinary or terminal order. -/
def OldSmall : Prop :=
  ∀ t : FiniteRootedTree,(t.order:ℕ)<5→
    ∀ i:Fin 17,eligible i→i≠16→incoming A i t=(clock i)^(t.order:ℕ)

def OldMode (e : FiniteRootedTree→ℝ) : Prop :=
  ∀ t : FiniteRootedTree,(t.order:ℕ)=5→
    ∀ i:Fin 17,eligible i→i≠16→incoming A i t=(clock i)^5+e t*oldH i

def ShiftedTen : Prop :=
  ∀ t : FiniteRootedTree,(t.order:ℕ)≤10→
    ∑ i:Fin 17,p i*Reviewed.norm A t i=beta (t.order:ℕ)

private theorem weighted_primitive_total (t : FiniteRootedTree) (ht:(t.order:ℕ)≤10)
    (hP : ShiftedTen) :
    (∑ i:Fin 17,b i*incoming A i t)=∑ i:Fin 17,b i*(clock i)^(t.order:ℕ) := by
  let n : Nat := t.order.val
  have hn : 0<n := t.order.property
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hn1 : (n:ℝ)+1≠0 := by positivity
  rw [full_primitive_adjoint,hP t ht,actualOrdinaryMoment _ ht]
  change (n:ℝ)*beta n=arReal.lit 1 (n+1)
  simp only [beta,arReal,Nat.cast_add,Nat.cast_one,Int.cast_one]
  field_simp [hn0,hn1]

noncomputable def modeAt (e : FiniteRootedTree→ℝ) (t : FiniteRootedTree) : ℝ :=
  if (t.order:ℕ)=5 then e t else 0

/-- The genuine last matrix row is solved by the actual b A = p,
b H = 0, and a nonzero terminal coefficient. No pointwise terminal
primitive is assumed. -/
theorem terminal_primitive (e : FiniteRootedTree→ℝ) (hS:OldSmall) (hM:OldMode e)
    (hP:ShiftedTen) (t:FiniteRootedTree) (h:(t.order:ℕ)≤5) :
    incoming A 16 t=(clock 16)^(t.order:ℕ)+modeAt e t*endH 16 := by
  let d (i:Fin 17) := b i*(incoming A i t-(clock i)^(t.order:ℕ)-modeAt e t*endH i)
  have total : (∑ i:Fin 17,d i)=0 := by
    have htot : (∑ i:Fin 17,d i)=
        (∑ i:Fin 17,b i*incoming A i t)-(∑ i:Fin 17,b i*(clock i)^(t.order:ℕ))-
          modeAt e t*(∑ i:Fin 17,b i*endH i) := by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold d
      ring
    rw [htot,weighted_primitive_total t (by omega) hP,endH_zero_mean,sub_self,mul_zero,sub_zero]
  have other (i : Fin 17) (hi:i≠16) : d i=0 := by
    by_cases elig : eligible i
    · by_cases h5 : (t.order:ℕ)=5
      · have old := hM t h5 i elig hi
        have hh : endH i=oldH i := by simp only [endH,if_neg hi]
        rw [show d i=b i*(incoming A i t-(clock i)^(t.order:ℕ)-modeAt e t*endH i) from rfl,
          modeAt,if_pos h5,old,h5,hh]
        ring
      · have old := hS t (by omega) i elig hi
        simp only [d,modeAt,if_neg h5,old,sub_self,zero_mul,sub_zero,mul_zero]
    · simp only [d,bInactive i elig,zero_mul]
  rw [Finset.sum_eq_single 16 (fun i _ hi=>other i hi) (by simp)] at total
  have prod :
      b 16*(incoming A 16 t-(clock 16)^(t.order:ℕ)-modeAt e t*endH 16)=0 := total
  have diff := (mul_eq_zero.mp prod).resolve_left final_weight_ne
  linarith only [diff]

private theorem smallAll (e:FiniteRootedTree→ℝ) (hS:OldSmall) (hM:OldMode e)
    (hP:ShiftedTen) (t:FiniteRootedTree) (ht:(t.order:ℕ)<5) (i:Active) :
    incoming A i.val t=(subC i)^(t.order:ℕ) := by
  by_cases hm:i.val=16
  · rw [subC,hm]
    have he : (t.order:ℕ)≠5 := by omega
    simpa only [modeAt,if_neg he,zero_mul,add_zero] using
      terminal_primitive e hS hM hP t (by omega)
  · exact hS t ht i.val i.property hm

private theorem modeAll (e:FiniteRootedTree→ℝ) (hS:OldSmall) (hM:OldMode e)
    (hP:ShiftedTen) (t:FiniteRootedTree) (ht:(t.order:ℕ)=5) (i:Active) :
    incoming A i.val t=(subC i)^5+e t*subH i := by
  by_cases hm:i.val=16
  · rw [subC,subH,hm]
    have h := terminal_primitive e hS hM hP t (by omega)
    rw [modeAt,if_pos ht,ht] at h
    exact h
  · simp only [subC,subH,endH,if_neg hm]
    exact hM t ht i.val i.property hm

/-- Assemble the already verified literal ordinary endpoint without
postulating terminal smallness, cardinal masses, or nonlinear moments.
Only the old small/mode data and shifted rooted order ten remain. -/
theorem conditional_real_order11 (e : FiniteRootedTree→ℝ)
    (hS : OldSmall) (hM : OldMode e) (hP : ShiftedTen) : HasOrder 11 A b := by
  have s (f:Fin 17→ℝ) : b ⬝ᵥ f=weighted subB (fun j=>f j.val) :=
    cutRead b f bInactive
  have a (f:Fin 17→ℝ) : b ⬝ᵥ (A*ᵥf)=weighted subP (fun j=>f j.val) := by
    rw [Matrix.dotProduct_mulVec,ordinary_adjoint]
    exact cutRead p f pInactive
  have l (j:Active) : subP j=subB j*(1-subC j) := (full_complement j.val).symm
  have m : weighted subB (fun _=>1)=1 :=
    (s (1:Fin 17→ℝ)).symm.trans weight_normalized
  have sh (t:FiniteRootedTree) (ht:(t.order:ℕ)≤10) :
      weighted subP (fun j=>Reviewed.norm A t j.val)=beta (t.order:ℕ) :=
    (cutRead p (Reviewed.norm A t) pInactive).symm.trans (hP t ht)
  have sc : weighted subB (fun j=>subC j^10)=moments 11 :=
    (s (fun j=>clock j^10)).symm.trans (by
      simpa only [dotProduct, moments, arReal, Int.cast_one, Nat.cast_ofNat, Nat.reduceAdd]
        using actualOrdinaryMoment 10 (by decide))
  have cr : weighted subB (fun j=>subC j^5*subH j)=0 :=
    (s (fun j=>clock j^5*endH j)).symm.trans actualEndLinearCross
  have sq : weighted subB (fun j=>subH j*subH j)=0 :=
    (s (fun j=>endH j*endH j)).symm.trans actualEndSquare
  exact hasOrder_of_shifted_endpoint A b Subtype.val subB subP subC subH e 5
    (by decide) s a l m (smallAll e hS hM hP) (modeAll e hS hM hP) sh sc cr sq

theorem conditional_real_exact_order11 (e : FiniteRootedTree→ℝ)
    (hS : OldSmall) (hM : OldMode e) (hP : ShiftedTen) :
    HasOrder 11 A b ∧ ¬HasOrder 12 A b :=
  ⟨conditional_real_order11 e hS hM hP,not_order_twelve⟩

#print axioms terminal_primitive
#print axioms conditional_real_exact_order11
end ERKPhysical.NativeOrdinary
