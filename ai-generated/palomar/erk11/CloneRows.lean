module

public import CloneClockCode
public import DecoderSemantics

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards Finset
open scoped Matrix
set_option maxRecDepth 120000
set_option maxHeartbeats 0

def cloneIdx (r : Fin 2) : Fin 17 := ⟨14+r.val,by omega⟩

noncomputable def liftedRead (r : Fin 2) (i : Nat) : ℝ := v ((liftedHIds[r.val]!)[i]!)
noncomputable def thetaRead (r : Fin 2) (i : Nat) : ℝ := v ((ThetaIds[r.val]!)[i]!)
noncomputable def etaRead (r : Fin 2) : ℝ := v (etaIds[r.val]!)
noncomputable def cloneOld (r : Fin 2) (i : Fin 17) : ℝ :=
  if i.val<(cloneIdx r).val then liftedRead r i.val else 0
noncomputable def oldNull (r : Fin 2) (i : Fin 17) : ℝ :=
  if i.val<(cloneIdx r).val then thetaRead r i.val else 0

private theorem mapR (ns : List Nat) (f : Nat→Ref) (g : Nat→ℝ)
    (h : ∀ k∈ns,Represents (f k) (g k)) : RList (ns.map f) (ns.map g) := by
  induction ns with
  | nil=>exact .nil
  | cons a ns ih=>exact .cons (h a (by simp)) (ih (fun k hk=>h k (by simp [hk])))

private theorem accumR {a : Ref} {b : ℝ} {ls : List Ref} {rs : List ℝ}
    (h : Represents a b) (r : RList ls rs) :
    Represents (accum arRef a ls) (accum arReal b rs) := by
  induction r generalizing a b with
  | nil=>exact h
  | cons hv _ ih=>exact ih (add_rep h hv)

private theorem accum_sum (s : ℝ) (ls : List ℝ) : accum arReal s ls=s+ls.sum := by
  induction ls generalizing s with
  | nil=>simp [accum]
  | cons a ls ih=>
    change accum arReal (s+a) ls=s+(a+ls.sum)
    rw [ih,add_assoc]

private theorem listRangeSum (n : Nat) (f : Nat→ℝ) :
    ((List.range n).map f).sum=∑ i∈range n,f i := by
  have h : (List.range n).toFinset=range n := by ext j; simp
  simpa only [h] using (List.sum_toFinset f (List.nodup_range (n:=n))).symm

private theorem decodedCloneTap (r : Fin 2) (j : Nat) :
    Represents (cloneTap r.val j)
      ((∑ k∈range (14+r.val-(j+1)),liftedRead r (j+1+k)*v ((idsA[j+1+k]!)[j]!))
        +etaRead r*thetaRead r j) := by
  have hz : Represents (some zeroAddr) (0:ℝ) := by
    have e : v zeroAddr=0 := zero_V
    rw [←e]
    exact immediate _
  have bits :
      RList
        ((List.range (14+r.val-(j+1))).map fun k =>
          arRef.mul (some (liftedHIds[r.val]!)[j+1+k]!) (some (idsA[j+1+k]!)[j]!))
        ((List.range (14+r.val-(j+1))).map fun k =>
          liftedRead r (j+1+k)*v ((idsA[j+1+k]!)[j]!)) :=
    mapR _ _ _ (fun k _=>mul_rep (immediate _) (immediate _))
  have e := accumR hz bits
  rw [accum_sum,zero_add,listRangeSum] at e
  exact add_rep e (mul_rep (immediate _) (immediate _))

private theorem literalCloneTap (r : Fin 2) (j : Fin 17) (h : j.val<(cloneIdx r).val) :
    A (cloneIdx r) j =
      (∑ k∈range ((cloneIdx r).val-(j.val+1)),
        liftedRead r (j.val+1+k)*v ((idsA[j.val+1+k]!)[j.val]!))
        +etaRead r*thetaRead r j.val := by
  have hmark : r.val=0∨r.val=1 := by omega
  have code : cloneTap r.val j.val=some (idsA[(cloneIdx r).val]!)[j.val]! := by
    rcases hmark with z|z
    · have e : j.val<14 := by simpa [cloneIdx,z] using h
      simp only [cloneIdx,z,Nat.add_zero]
      exact _root_.of_decide_eq_true (memberTrue cloneTapGate0 e)
    · have e : j.val<15 := by simpa [cloneIdx,z] using h
      simp only [cloneIdx,z]
      exact _root_.of_decide_eq_true (memberTrue cloneTapGate1 e)
  rw [A,af,if_pos h]
  exact decodedCloneTap r j.val _ code

/-- True affine clone relation on every physical column, including all
rough columns and both signed repeated-u columns. No order, rank or clock
hypotheses are used here. -/
theorem literalCloneRow (r : Fin 2) :
    (fun j=>A (cloneIdx r) j)=cloneOld r ᵥ* A+etaRead r • oldNull r := by
  funext j
  let n := (cloneIdx r).val
  let f (i : Nat) := if i<n then liftedRead r i*v (af i j.val) else 0
  have fnz (i : Nat) (hi : ¬(i<n)) : f i=0 := by simp [f,hi]
  have fcut : (∑ i∈range 17,f i)=∑ i∈range n,f i := by
    symm
    apply Finset.sum_subset (range_mono (by have := (cloneIdx r).isLt; omega))
    intro i _ hi
    exact fnz i (by simpa [mem_range] using hi)
  have hf : (cloneOld r ᵥ* A) j=∑ i∈range n,f i := by
    rw [Matrix.vecMul_apply,←fcut,←Fin.sum_univ_eq_sum_range f 17]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val<n <;> simp [cloneOld,A,f,n,hi]
  have past (i : Nat) (hi : i≤j.val) : f i=0 := by
    simp [f,af,Nat.not_lt.mpr hi,zero_V]
  change A (cloneIdx r) j=(cloneOld r ᵥ* A) j+etaRead r*oldNull r j
  rw [hf]
  by_cases hj : j.val<n
  · rw [literalCloneTap r j hj,oldNull,if_pos hj]
    have hn : j.val+1+(n-(j.val+1))=n := Nat.add_sub_of_le (by omega)
    have hsplit : (∑ i∈range n,f i)=(∑ i∈range (j.val+1),f i)+
        ∑ k∈range (n-(j.val+1)),f (j.val+1+k) := by
      rw [←Finset.sum_range_add,hn]
    rw [hsplit,Finset.sum_eq_zero (fun i hi=>past i (by have := mem_range.mp hi; omega)),zero_add]
    congr 1
    symm
    apply Finset.sum_congr rfl
    intro k hk
    have hnk : j.val+1+k<n := by have := mem_range.mp hk; omega
    have hkj : j.val<j.val+1+k := by omega
    simp only [f,if_pos hnk,af,if_pos hkj]
  · have hA : A (cloneIdx r) j=0 := strict (by change n≤j.val;omega)
    rw [hA,oldNull,if_neg hj,mul_zero,add_zero]
    symm
    exact Finset.sum_eq_zero (fun i hi=>past i (by have := mem_range.mp hi;omega))

/-- The actual clone works on arbitrary old physical profile vectors,
not merely on the scalar column of ones. -/
theorem literalCloneRead (r : Fin 2) (f : Fin 17→ℝ) :
    (A *ᵥ f) (cloneIdx r)=
      cloneOld r ⬝ᵥ (A *ᵥ f)+etaRead r*(oldNull r ⬝ᵥ f) := by
  rw [Matrix.mulVec_apply_eq_sum]
  change (fun j=>A (cloneIdx r) j) ⬝ᵥ f=_
  rw [literalCloneRow,Matrix.dotProduct_mulVec]
  simp only [dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]

#print axioms literalCloneRow
#print axioms literalCloneRead
end ERKPhysical.ClockMesh
