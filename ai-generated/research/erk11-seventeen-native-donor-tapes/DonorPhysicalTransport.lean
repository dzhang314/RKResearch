module

public import DonorResidualPhysical

@[expose] public section

namespace ERKPhysical.Donor
open Cards ClockMesh NativeScalar Finset ERKShort
open scoped Matrix
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem adjRepNative (i j : Nat) : Represents (adjRef i j) (adjRaw i j) := by
  by_cases hi : i<3
  · simp only [adjRef,adjRaw,if_pos hi,qRef,qRaw]
    exact immediate _
  by_cases he : i=3
  · simp only [adjRef,adjRaw,if_neg hi,if_pos he,thRef,thRaw]
    exact immediate _
  · simp only [adjRef,adjRaw,if_neg hi,if_neg he,qRef,qRaw]
    exact immediate _

theorem rhsRepNative (i j : Nat) : Represents (rhsRef i j) (rhsRaw i j) := by
  have ell : Represents (lamRef j) (thRaw j*(v (donorNode[j]!)-v 3)) :=
    mul_rep (immediate _) (subRep (immediate _) (immediate _))
  by_cases hi : i<3
  · simp only [rhsRef,rhsRaw,if_pos hi]
    exact subRep (immediate _) (mul_rep (immediate _) (immediate _))
  by_cases he : i=3
  · simp only [rhsRef,rhsRaw,if_neg hi,if_pos he]
    exact add_rep (mul_rep (immediate _) ell) (mul_rep (immediate _) (immediate _))
  · simp only [rhsRef,rhsRaw,if_neg hi,if_neg he]
    exact add_rep (add_rep
      (subRep (immediate _) (mul_rep (immediate _) (immediate _))) (mul_rep (immediate _) ell))
      (mul_rep (immediate _) (immediate _))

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

theorem lhsRepNative (i j : Nat) :
    Represents (lhsRef i j)
      (∑ k∈range (14-(j+1)),adjRaw i (j+1+k)*v ((idsA[j+1+k]!)[j]!)) := by
  have hz : Represents (some zeroAddr) (0:ℝ) := by
    have h : v zeroAddr=0 := zero_V
    rw [←h]
    exact immediate _
  have bits :
      RList
        ((List.range (14-(j+1))).map fun k =>
          arRef.mul (adjRef i (j+1+k)) (some (idsA[j+1+k]!)[j]!))
        ((List.range (14-(j+1))).map fun k =>
          adjRaw i (j+1+k)*v ((idsA[j+1+k]!)[j]!)) :=
    mapR _ _ _ (fun k _=>mul_rep (adjRepNative i (j+1+k)) (immediate _))
  have e := accumR hz bits
  rw [accum_sum,zero_add,listRangeSum] at e
  exact e

theorem strictSumNative (i : Nat) (j : Fin 17) (hj : j.val<14) :
    (leftAdj i ᵥ* A) j=
      ∑ k∈range (14-(j.val+1)),adjRaw i (j.val+1+k)*v ((idsA[j.val+1+k]!)[j.val]!) := by
  let f (k : Nat) := if k<14 then adjRaw i k*v (af k j.val) else 0
  have cut : (∑ k∈range 17,f k)=∑ k∈range 14,f k := by
    symm
    refine Finset.sum_subset (range_mono (by decide)) ?_
    intro k _ h
    have h' : ¬(k<14) := by simpa [mem_range] using h
    simp [f,h']
  have E : (leftAdj i ᵥ* A) j=∑ k∈range 14,f k := by
    rw [Matrix.vecMul_apply,←cut,←Fin.sum_univ_eq_sum_range f 17]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.val<14 <;> simp [A,leftAdj,oldRead,f,hk]
  rw [E]
  have earlier : ∑ k∈range (j.val+1),f k=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := mem_range.mp hk
    have hn : ¬(j.val<k) := by omega
    simp [f,af,hn,zero_V]
  have e : j.val+1+(14-(j.val+1))=14 := Nat.add_sub_of_le (by omega)
  have hd :
      (∑ k∈range 14,f k)=(∑ k∈range (j.val+1),f k)+
        ∑ k∈range (14-(j.val+1)),f (j.val+1+k) := by
    rw [←Finset.sum_range_add,e]
  rw [hd,earlier,zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have h := mem_range.mp hk
  have h1 : j.val+1+k<14 := by omega
  have h2 : j.val<j.val+1+k := by omega
  simp [f,af,h1,h2]

theorem rhsEqNative (i : Nat) (j : Fin 17) (hj : j.val<14)
    (h : clock j=v (donorNode[j.val]!)) :
    rightAdj i j=rhsRaw i j.val := by
  have old13 : (13:Fin 17).val<14 := by decide
  simp [rightAdj,rhsRaw,lambda,theta,sigma,q,oldRead,hj,old13,h]


end ERKPhysical.Donor
