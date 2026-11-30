module

public import DonorResidualCode
public import NativeScalarPayout

@[expose] public section

namespace ERKPhysical.Donor
open Cards ClockMesh NativeScalar Finset ERKShort
open scoped Matrix
set_option maxRecDepth 120000
set_option maxHeartbeats 0

noncomputable def qRaw (i j : Nat) := v ((shiftIds[i]!)[j]!)
noncomputable def thRaw (j : Nat) := v (thetaIds[j]!)
noncomputable def sgRaw (j : Nat) := v (sigmaIds[j]!)
noncomputable def cbRaw (i : Nat) := v (schurIds[i]!)
noncomputable def oldRead (f : Nat→ℝ) (j : Fin 17) : ℝ := if j.val<14 then f j.val else 0
noncomputable def q (i : Nat) : Fin 17→ℝ := oldRead (qRaw i)
noncomputable def theta : Fin 17→ℝ := oldRead thRaw
noncomputable def sigma : Fin 17→ℝ := oldRead sgRaw
noncomputable def lambda (j : Fin 17) : ℝ := theta j*(clock j-v 3)

noncomputable def adjRaw (i j : Nat) : ℝ :=
  if i<3 then qRaw i j else if i=3 then thRaw j else qRaw 3 j
noncomputable def leftAdj (i : Nat) : Fin 17→ℝ := oldRead (adjRaw i)

noncomputable def rightAdj (i : Nat) (j : Fin 17) : ℝ :=
  if i<3 then q (i+1) j-q (i+1) 13*theta j
  else if i=3 then cbRaw 0*lambda j+cbRaw 1*sigma j
  else q 4 j-q 4 13*theta j+cbRaw 2*lambda j+cbRaw 3*sigma j

noncomputable def rhsRaw (i j : Nat) : ℝ :=
  let ell := thRaw j*(v (donorNode[j]!)-v 3)
  if i<3 then qRaw (i+1) j-qRaw (i+1) 13*thRaw j
  else if i=3 then cbRaw 0*ell+cbRaw 1*sgRaw j
  else qRaw 4 j-qRaw 4 13*thRaw j+cbRaw 2*ell+cbRaw 3*sgRaw j

private theorem adjRep (i j : Nat) : Represents (adjRef i j) (adjRaw i j) := by
  by_cases hi : i<3
  · simp only [adjRef,adjRaw,if_pos hi,qRef,qRaw]
    exact immediate _
  by_cases he : i=3
  · simp only [adjRef,adjRaw,if_neg hi,if_pos he,thRef,thRaw]
    exact immediate _
  · simp only [adjRef,adjRaw,if_neg hi,if_neg he,qRef,qRaw]
    exact immediate _

private theorem rhsRep (i j : Nat) : Represents (rhsRef i j) (rhsRaw i j) := by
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

private theorem lhsRep (i j : Nat) :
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
    mapR _ _ _ (fun k _=>mul_rep (adjRep i (j+1+k)) (immediate _))
  have e := accumR hz bits
  rw [accum_sum,zero_add,listRangeSum] at e
  exact e

private theorem strictSum (i : Nat) (j : Fin 17) (hj : j.val<14) :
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

private theorem rhsEq (i : Nat) (j : Fin 17) (hj : j.val<14)
    (h : clock j=v (donorNode[j.val]!)) :
    rightAdj i j=rhsRaw i j.val := by
  have old13 : (13:Fin 17).val<14 := by decide
  simp [rightAdj,rhsRaw,lambda,theta,sigma,q,oldRead,hj,old13,h]

private theorem cert (i : Nat) (j : Fin 17) (hj : j.val<14)
    (hclock : clock j=v (donorNode[j.val]!)) (addr : Nat)
    (code : residualRef i j.val=some addr) (zero : v addr=0) :
    (leftAdj i ᵥ* A) j=rightAdj i j := by
  have h := subRep (lhsRep i j.val) (rhsRep i j.val) addr code
  rw [←strictSum i j hj,←rhsEq i j hj hclock,zero] at h
  exact sub_eq_zero.mp h.symm

private theorem actualU : clock 12=v (donorNode[(12:Fin 17).val]!) := c12
private theorem actualT : clock 11=v (donorNode[(11:Fin 17).val]!) := c11
private theorem actualD : clock 10=v (donorNode[(10:Fin 17).val]!) := c10
private theorem actualB : clock 9=v (donorNode[(9:Fin 17).val]!) := c9

private theorem read1 : (leftAdj 1 ᵥ* A) 12=rightAdj 1 12 := by
  have hz : v 790=0 := by
    have h := physical_constraints (1:Fin 8)
    change v (shortOut[1]!)=0 at h
    rw [show shortOut[1]! = 790 by decide +kernel] at h
    exact h
  exact cert 1 12 (by decide) actualU 790 zeroOutput1 hz

private theorem read2 : (leftAdj 2 ᵥ* A) 12=rightAdj 2 12 := by
  have hz : v 793=0 := by
    have h := physical_constraints (2:Fin 8)
    change v (shortOut[2]!)=0 at h
    rw [show shortOut[2]! = 793 by decide +kernel] at h
    exact h
  exact cert 2 12 (by decide) actualU 793 zeroOutput2 hz

private theorem read3 : (leftAdj 2 ᵥ* A) 11=rightAdj 2 11 := by
  have hz : v 828=0 := by
    have h := physical_constraints (3:Fin 8)
    change v (shortOut[3]!)=0 at h
    rw [show shortOut[3]! = 828 by decide +kernel] at h
    exact h
  exact cert 2 11 (by decide) actualT 828 zeroOutput3 hz

private theorem read4 : (leftAdj 3 ᵥ* A) 10=rightAdj 3 10 := by
  have hz : v 904=0 := by
    have h := physical_constraints (4:Fin 8)
    change v (shortOut[4]!)=0 at h
    rw [show shortOut[4]! = 904 by decide +kernel] at h
    exact h
  exact cert 3 10 (by decide) actualD 904 zeroOutput4 hz

private theorem read5 : (leftAdj 4 ᵥ* A) 10=rightAdj 4 10 := by
  have hz : v 911=0 := by
    have h := physical_constraints (5:Fin 8)
    change v (shortOut[5]!)=0 at h
    rw [show shortOut[5]! = 911 by decide +kernel] at h
    exact h
  exact cert 4 10 (by decide) actualD 911 zeroOutput5 hz

private theorem read6 : (leftAdj 4 ᵥ* A) 9=rightAdj 4 9 := by
  have hz : v 1028=0 := by
    have h := physical_constraints (6:Fin 8)
    change v (shortOut[6]!)=0 at h
    rw [show shortOut[6]! = 1028 by decide +kernel] at h
    exact h
  exact cert 4 9 (by decide) actualB 1028 zeroOutput6 hz

/-- The six exact square-system equations are the literal physical
adjoint residuals on the four relevant late donors. No prefix rank or
nominal donor matrix is assumed. -/
theorem directResidualJoins :
    (leftAdj 1 ᵥ* A) 12=rightAdj 1 12 ∧
    (leftAdj 2 ᵥ* A) 12=rightAdj 2 12 ∧
    (leftAdj 2 ᵥ* A) 11=rightAdj 2 11 ∧
    (leftAdj 3 ᵥ* A) 10=rightAdj 3 10 ∧
    (leftAdj 4 ᵥ* A) 10=rightAdj 4 10 ∧
    (leftAdj 4 ᵥ* A) 9=rightAdj 4 9 :=
  ⟨read1,read2,read3,read4,read5,read6⟩


#print axioms directResidualJoins
end ERKPhysical.Donor
