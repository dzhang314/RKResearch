module

public import DecoderSemantics

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards Finset ERK11ClockDecoder
open scoped Matrix
set_option maxRecDepth 120000
set_option maxHeartbeats 0

noncomputable def ratioRead (i : Nat) := v (ratioIds[i]!)
noncomputable def tap (i k : Nat) := v ((idsA[i+7]!)[k+7]!)
noncomputable def previous (i : Nat) : List (ℝ × (Nat→ℝ)) :=
    (List.range i).map (fun k => (tap i k, fun j=>DReal j (ratioRead k)))

private theorem scaleNZ : v scaleAddr≠0 := nz_sound (by decide +kernel)

private theorem ratioReal (i : Nat) (hi : i<7) :
    ratioRead i = v (XIds[i]!)/v scaleAddr := by
  have e := _root_.of_decide_eq_true (memberTrue ratios_gate hi)
  exact (divRep (immediate _) (immediate _)) _ e

private theorem mapR (ls : List Nat) (f : Nat→Ref) (g : Nat→ℝ)
    (h : ∀ k ∈ ls, Represents (f k) (g k)) :
    RList (ls.map f) (ls.map g) := by
  induction ls with
  | nil => exact .nil
  | cons a ls ih =>
    exact .cons (h a (by simp)) (ih (fun k hk=>h k (by simp [hk])))

private theorem accumR {a : Ref} {b : ℝ} {ls : List Ref} {rs : List ℝ}
    (h : Represents a b) (r : RList ls rs) :
    Represents (accum arRef a ls) (accum arReal b rs) := by
  induction r generalizing a b with
  | nil=>exact h
  | cons hg _ ih=>exact ih (add_rep h hg)

private theorem accum_sum (s : ℝ) (ls : List ℝ) : accum arReal s ls=s+ls.sum := by
  induction ls generalizing s with
  | nil=>simp [accum]
  | cons a ls ih=>
    change accum arReal (s+a) ls=s+(a+ls.sum)
    rw [ih,add_assoc]

private theorem tap_sum (ls : List (ℝ×(Nat→ℝ))) (j : Nat) :
    tapColumn ls j=(ls.map fun (a,g)=>a*g j).sum := by
  induction ls with
  | nil=>rfl
  | cons item ls ih=>
    obtain ⟨a,g⟩:=item
    simp [tapColumn,ih]

private theorem mass_sum (ls : List (ℝ×(Nat→ℝ))) :
    tapMass ls=(ls.map Prod.fst).sum := by
  induction ls with
  | nil=>rfl
  | cons item ls ih=>
    obtain ⟨a,g⟩:=item
    simp [tapMass,ih]

private theorem BRep (i j : Nat) :
    Represents (ev arRef (some ratioIds[i]!) (refs (mixBIds[j]!)))
      (BReal j (ratioRead i)) :=
  evRep (immediate _) (dataRep (mixBIds[j]!).toList)

private theorem DRep (i j : Nat) :
    Represents (ev arRef (some ratioIds[i]!) (refs (derivBIds[j]!)))
      (DReal j (ratioRead i)) :=
  evRep (immediate _) (dataRep (derivBIds[j]!).toList)

private theorem selectedRep (i j : Nat) :
    Represents (selectedLow i j)
      (v scaleAddr*BReal j (ratioRead i)-tapColumn (previous i) j) := by
  have g0 : Represents (some zeroAddr) (0:ℝ) := by
    have h : v zeroAddr=0 := zero_V
    rw [←h]
    exact immediate _
  have r :
    RList
      ((List.range i).map fun k =>
        arRef.mul (some (idsA[i+7]!)[k+7]!)
          (ev arRef (some ratioIds[k]!) (refs (derivBIds[j]!))))
      ((List.range i).map fun k => tap i k * DReal j (ratioRead k)) :=
    mapR _ _ _ (fun k _ => mul_rep (immediate _) (DRep k j))
  have r0 := accumR g0 r
  rw [accum_sum,zero_add,←show tapColumn (previous i) j=
    ((List.range i).map fun k => tap i k * DReal j (ratioRead k)).sum by
    rw [tap_sum]; simp [previous,Function.comp_def]] at r0
  exact subRep (mul_rep (immediate _) (BRep i j)) r0

private theorem lowGate (i : Nat) (hi : i<7) :
    (List.range 7).all (fun j=>decide (selectedLow i j = some (idsA[i+7]!)[j]!))=true := by
  have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_tap_7
  · exact high_tap_8
  · exact high_tap_9
  · exact high_tap_10
  · exact high_tap_11
  · exact high_tap_12
  · exact high_tap_13

private theorem lowTap (i j : Nat) (hi : i<7) (hj : j<7) :
    v (af (i+7) j)=v scaleAddr*BReal j (ratioRead i)-tapColumn (previous i) j := by
  rw [af,if_pos (by omega)]
  exact selectedRep i j _ (_root_.of_decide_eq_true (memberTrue (lowGate i hi) hj))

private theorem sum7_range (f : Nat→ℝ) : ∑ i∈range 7,f i=sum7 f := by
  rw [sum_range_succ f 6,sum_range_succ f 5,sum_range_succ f 4,sum_range_succ f 3,
      sum_range_succ f 2,sum_range_succ f 1,sum_range_succ f 0,sum_range_zero]
  simp [sum7]

private theorem previous_mass (i : Nat) : tapMass (previous i)=∑ k∈range i,tap i k := by
  rw [mass_sum,previous,List.map_map]
  have e : (List.range i).toFinset=range i := by ext j; simp [List.mem_range,Finset.mem_range]
  simpa only [Function.comp_def,e] using
    (List.sum_toFinset (tap i) (List.nodup_range (n:=i))).symm

private theorem derivativeDonors (i : Nat) :
    ∀ q ∈ previous i,sum7 q.2=1 := by
  intro q h
  unfold previous at h
  obtain ⟨k,_,hr⟩:=List.mem_map.mp h
  rw [←hr]
  exact DReal_sum (ratioRead k)

def highIndex (i : Fin 7) : Fin 17 := ⟨i.val+7,by omega⟩

/-- The actual native matrix clocks of physical 8 through 14, including
the two genuine repetitions. All addresses and reciprocal guards are of
the same literal 17-stage real tableau. -/
theorem literalHighClock (i : Fin 7) : (A *ᵥ 1) (highIndex i)=v (XIds[i.val]!) := by
  let n := i.val
  have hn : n<7 := i.isLt
  let f (j : Nat) := v (af (n+7) j)
  have hcut : (∑ j∈range 17,f j)=∑ j∈range (n+7),f j := by
    symm
    apply Finset.sum_subset (range_mono (by omega))
    intro j _ hj
    have h : ¬j<n+7 := by simpa using hj
    simp [f,af,h,zero_V]
  have hk : (∑ j∈range (n+7),f j)=(∑ j∈range 7,f j)+∑ j∈range n,f (7+j) := by
    rw [show n+7=7+n by omega,Finset.sum_range_add]
  have low : (∑ j∈range 7,f j)=sum7 (fun j=>v scaleAddr*BReal j (ratioRead n)
      -tapColumn (previous n) j) := by
    rw [←sum7_range]
    apply Finset.sum_congr rfl
    intro j hj
    exact lowTap n j hn (mem_range.mp hj)
  have highs : (∑ j∈range n,f (7+j))=tapMass (previous n) := by
    rw [previous_mass]
    apply Finset.sum_congr rfl
    intro j hj
    have h : 7+j<n+7 := by have := mem_range.mp hj; omega
    simp [f,af,h,tap,add_comm 7 j,mem_range.mp hj]
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [A,Pi.one_apply,mul_one,highIndex]
  change (∑ j : Fin 17,f j.val)=v (XIds[n]!)
  rw [Fin.sum_univ_eq_sum_range f 17,hcut,hk,low,highs,
      high_clock (v scaleAddr) (ratioRead n) (fun j=>BReal j (ratioRead n)) (previous n)
        (BReal_sum (ratioRead n)) (derivativeDonors n),
      ratioReal n hn]
  field_simp [scaleNZ]

theorem repeatedU : (A *ᵥ 1) 12=v 3 := by
  have h := literalHighClock (5:Fin 7)
  exact h

theorem repeatedV : (A *ᵥ 1) 13=v 3 := by
  have h := literalHighClock (6:Fin 7)
  exact h

#print axioms literalHighClock
#print axioms repeatedU
#print axioms repeatedV
end ERKPhysical.ClockMesh

