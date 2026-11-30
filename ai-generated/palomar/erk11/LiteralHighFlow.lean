module

public import HighLeakReal
public import PrefixRankProfile

@[expose] public section

namespace ERKPhysical.ClockMesh
open ERKPhysical.PrefixRank Cards ERKEndpoint ERKEndpoint.Reviewed Finset RKResearch
open scoped Matrix
set_option maxRecDepth 125000
set_option maxHeartbeats 0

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



private theorem allLowAddr (i : Nat) (hi : i < 7) :
    (List.range 7).all (fun j=>decide (selectedLow i j=some (idsA[i+7]!)[j]!))=true := by
  have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_tap_7
  · exact high_tap_8
  · exact high_tap_9
  · exact high_tap_10
  · exact high_tap_11
  · exact high_tap_12
  · exact high_tap_13

theorem actualLowerHighTap (i j : Nat) (hi : i < 7) (hj : j < 7) :
    coeffRead (i+7) j=
      v scaleAddr*BReal j (ratioRead i)-∑ k∈range i,tap i k*DReal j (ratioRead k) := by
  have hz : Represents (some zeroAddr) (0:ℝ) := by
    rw [←show v zeroAddr=0 from zero_V]
    exact immediate _
  have bits :
      RList
        ((List.range i).map fun k=>
          arRef.mul (some (idsA[i+7]!)[k+7]!)
            (ev arRef (some ratioIds[k]!) (refs (derivBIds[j]!))))
        ((List.range i).map fun k=>tap i k*DReal j (ratioRead k)) :=
    mapR _ _ _ (fun k _=>mul_rep (immediate _) (evRep (immediate _) (dataRep (derivBIds[j]!).toList)))
  have b := accumR hz bits
  rw [accum_sum,zero_add,listRangeSum] at b
  have h := subRep (mul_rep (immediate scaleAddr)
      (evRep (immediate (ratioIds[i]!)) (dataRep (mixBIds[j]!).toList))) b
  have eq := _root_.of_decide_eq_true (memberTrue (allLowAddr i hi) hj)
  rw [coeffRead,af,if_pos (by omega : j < i+7)]
  exact h _ eq

def highAt (j : Nat) : Fin 17 := pIndex (j+7)

theorem highAt_eq (i : Fin 7) : highAt i.val=highIndex i := by
  exact Fin.ext (Nat.mod_eq_of_lt (by have := i.isLt; omega))

theorem highClockBinding (i : Nat) (hi : i < 7) :
    (A *ᵥ 1) (highAt i)=v scaleAddr*ratioRead i := by
  rw [highAt_eq (⟨i,hi⟩:Fin 7),literalHighClock]
  have j := _root_.of_decide_eq_true (memberTrue ratios_gate hi)
  have r : ratioRead i=v (XIds[i]!)/v scaleAddr :=
    (divRep (immediate _) (immediate _)) _ j
  have hz : v scaleAddr≠0 := nz_sound (by decide +kernel)
  rw [r]
  field_simp [hz]

/-- Actual old profile vector on all seventeen coordinates for a reviewed
ordered graft. Although it has rough entries, strictness alone lets us
truncate the donor advance below the actual high receiver. -/
noncomputable def allProfile (t : Tree) : Fin 17→ℝ :=
  ERKEndpoint.Reviewed.norm A (toRK t)
noncomputable def highPrimitive (i : Nat) (t : Tree) : ℝ :=
  incoming A (highAt i) (toRK t)

theorem highProfileValue (i : Nat) (t : Tree) :
    Tree.profile (highPrimitive i) t=allProfile t (highAt i) :=
  profile_eq A (highAt i) t

private theorem primitive_as_advance (i : Fin 17) (t : Tree) :
    incoming A i (toRK t)=(t.order:ℝ)*(A*ᵥallProfile t) i := by
  simp only [incoming,allProfile,ERKEndpoint.Reviewed.norm,Matrix.mulVec_apply_eq_sum,
    FiniteRootedTree.factorial,PNat.mul_coe,Nat.cast_mul,ord,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem strict_high_parts (i : Nat) (hi : i < 7) (f : Fin 17→ℝ) :
    (A*ᵥf) (highAt i)=
      (∑ j∈range 7,coeffRead (i+7) j*f (pIndex j))+
      (∑ j∈range i,tap i j*f (highAt j)) := by
  let g (j : Nat) := coeffRead (i+7) j*f (pIndex j)
  have hrow : (highAt i).val=i+7 := Nat.mod_eq_of_lt (by omega)
  have hf : (A*ᵥf) (highAt i)=∑ j∈range 17,g j := by
    rw [Matrix.mulVec_apply_eq_sum,←Fin.sum_univ_eq_sum_range g 17]
    apply Finset.sum_congr rfl
    intro j _
    have s : pIndex j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simp [A,coeffRead,g,hrow,s]
  have hcut : (∑ j∈range 17,g j)=∑ j∈range (7+i),g j := by
    symm
    apply Finset.sum_subset (range_mono (by omega))
    intro j hj hnot
    have hnot' : ¬(j < i+7) := by simpa [Nat.add_comm i 7,mem_range] using hnot
    simp [g,coeffRead,af,hnot',zero_V]
  rw [hf,hcut,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have uh : 7+j < i+7 := by have := mem_range.mp hj;omega
  simp [g,coeffRead,af,uh,mem_range.mp hj,highAt,tap,Nat.add_comm 7 j]

private theorem factor_high (i : Nat) (hi : i < 7) (f : Fin 17→ℝ) :
    (∑ j∈range 7,coeffRead (i+7) j*f (pIndex j))=
       v scaleAddr*(∑ j∈range 7,BReal j (ratioRead i)*f (pIndex j))-
       ∑ k∈range i,tap i k*(∑ j∈range 7,DReal j (ratioRead k)*f (pIndex j)) := by
  have prep :
      (∑ j∈range 7,coeffRead (i+7) j*f (pIndex j))=
        ∑ j∈range 7,(v scaleAddr*BReal j (ratioRead i)-
          ∑ k∈range i,tap i k*DReal j (ratioRead k))*f (pIndex j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [actualLowerHighTap i j hi (mem_range.mp hj)]
  rw [prep]
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Actual differentiated source plus chronological donor flow, before
the degree-five leakage test or any high rooted honesty is assumed. -/
theorem literalHighFlow (i : Nat) (hi : i < 7) (t : Tree) :
    highPrimitive i t=
      (t.order:ℝ)*v scaleAddr*(∑ j∈range 7,BReal j (ratioRead i)*allProfile t (pIndex j))+
      ∑ k∈range i,tap i k*((t.order:ℝ)*Tree.profile (highPrimitive k) t-
        (t.order:ℝ)*(∑ j∈range 7,DReal j (ratioRead k)*allProfile t (pIndex j))) := by
  rw [highPrimitive,primitive_as_advance,strict_high_parts i hi,factor_high i hi]
  simp only [highProfileValue]
  rw [mul_add,mul_sub]
  have h :
      (t.order:ℝ)*(∑ k∈range i,tap i k*allProfile t (highAt k))-
        (t.order:ℝ)*(∑ k∈range i,tap i k*
          (∑ j∈range 7,DReal j (ratioRead k)*allProfile t (pIndex j)))=
      ∑ k∈range i,tap i k*((t.order:ℝ)*allProfile t (highAt k)-
        (t.order:ℝ)*(∑ j∈range 7,DReal j (ratioRead k)*allProfile t (pIndex j))) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [←h]
  ring

#print axioms literalHighFlow
end ERKPhysical.ClockMesh
