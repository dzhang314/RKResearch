module

public import ClockDecoder
public import ClockMeshCode
public import CardSemantic
public import CardLaws

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards Finset ERK11ClockDecoder ERKShort
open scoped Matrix
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem memberTrue {n : Nat} {f : Nat→Bool}
    (h : (List.range n).all f=true) {j : Nat} (hj : j<n) : f j=true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem subRep {a b : Ref} {x y : ℝ} (ha : Represents a x) (hb : Represents b y) :
    Represents (subR arRef a b) (x-y) := by
  simpa only [subR,sub_eq_add_neg] using add_rep ha (neg_rep hb)

theorem divRep {a b : Ref} {x y : ℝ} (ha : Represents a x) (hb : Represents b y) :
    Represents (divR arRef a b) (x/y) := by
  simpa only [divR,div_eq_mul_inv] using mul_rep ha (inv_rep hb)

theorem sourceW_bounds : 0<v wAddr ∧ v wAddr<1 := by
  have hb := all_material_bounds wAddr (by decide +kernel)
  change ((dbox wAddr).lo:ℝ)≤v wAddr*(U:ℝ) ∧
    v wAddr*(U:ℝ)≤((dbox wAddr).hi:ℝ) at hb
  have l : 0<(dbox wAddr).lo := by decide +kernel
  have u : (dbox wAddr).hi<U := by decide +kernel
  have lr : (0:ℝ)<(dbox wAddr).lo := by exact_mod_cast l
  have ur : ((dbox wAddr).hi:ℝ)<(U:ℝ) := by exact_mod_cast u
  constructor
  · by_contra! no
    have eq := mul_nonpos_of_nonpos_of_nonneg no Box.u_pos.le
    linarith only [lr,hb.1,eq]
  · by_contra! no
    have eq := mul_le_mul_of_nonneg_right no Box.u_pos.le
    linarith only [ur,hb.2,eq]

private theorem sourceUnits : good (v wAddr) Inv.inv := by
  let w : ℝ := v wAddr
  obtain ⟨hw0,hw1⟩ := sourceW_bounds
  have hD : decoderScale w≠0 := by
    unfold decoderScale
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact ne_of_gt hw0))
        (sub_ne_zero.mpr (by linarith)))
      (sub_ne_zero.mpr (by linarith))
  intro a ha
  apply mul_inv_cancel₀
  simp only [pivots,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · simpa [h] using hD
  · subst a
    have e : decoderScale w=rawQuot w 0 0*rawDen w 0 0 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 0 1*rawDen w 0 1 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 0 2*rawDen w 0 2 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 0 3*rawDen w 0 3 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 2 1*rawDen w 2 1 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 2 2*rawDen w 2 2 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 2 3*rawDen w 2 3 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 3 1*rawDen w 3 1 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 3 2*rawDen w 3 2 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 3 3*rawDen w 3 3 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 3 4*rawDen w 3 4 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 4 1*rawDen w 4 1 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 5 1*rawDen w 5 1 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 5 3*rawDen w 5 3 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))
  · subst a
    have e : decoderScale w=rawQuot w 6 1*rawDen w 6 1 := by
      simp only [decoderScale,rawQuot,rawDen]; ring
    intro hz
    exact hD (e.trans (by rw [hz,mul_zero]))

private theorem intRep (cs : List Int) :
    RList (integerRef cs) (cs.map fun n => (n:ℝ)) := by
  induction cs with
  | nil => exact .nil
  | cons a as ih =>
    exact .cons (by simpa [arRef,arReal] using literal_rep a 1) ih

private theorem sourcePoly (i j : Nat) (hi : i<7) (hj : j<5) (x : ℝ) :
    ev arReal x ((NumCs[i]!)[j]!.map fun n => (n:ℝ))=rawNum x i j ∧
      ev arReal x ((DenCs[i]!)[j]!.map fun n => (n:ℝ))=rawDen x i j := by
  have ri : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  have rj : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
  rcases ri with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases rj with rfl|rfl|rfl|rfl|rfl <;>
    constructor <;>
    norm_num [NumCs,DenCs,ev,arReal,rawNum,rawDen] <;> ring

private theorem rawRef (i : Nat) (hi : i<7) :
    (List.range 5).all (fun j => decide (sourceCoefficient i j=some (rawBIds[i]!)[j+1]!))=true := by
  have ri : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases ri with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact raw_gate_0
  · exact raw_gate_1
  · exact raw_gate_2
  · exact raw_gate_3
  · exact raw_gate_4
  · exact raw_gate_5
  · exact raw_gate_6

private theorem rawCoeff (i j : Nat) (hi : i<7) (hj : j<5) :
    v ((rawBIds[i]!)[j+1]!)=coefficient (v wAddr) Inv.inv i j := by
  have e := _root_.of_decide_eq_true (memberTrue (rawRef i hi) hj)
  have hn := evRep (immediate wAddr) (intRep ((NumCs[i]!)[j]!))
  have hd := evRep (immediate wAddr) (intRep ((DenCs[i]!)[j]!))
  obtain ⟨a,b⟩ := sourcePoly i j hi hj (v wAddr)
  rw [a] at hn
  rw [b] at hd
  simpa [coefficient,div_eq_mul_inv] using (divRep hn hd) _ e

private theorem mixCoeff (i k : Nat) (hi : i<7) (hk : k<6) :
    v ((mixBIds[i]!)[k]!)=mix (v mixAddr) (fun j=>v ((rawBIds[j]!)[k]!)) i := by
  have hi0:=memberTrue mixed_gate hi
  have he:=_root_.of_decide_eq_true (memberTrue hi0 hk)
  by_cases h5 : i=5
  · simp only [mixedCoefficient,h5,if_pos] at he
    simp only [mix,h5,if_pos]
    exact subRep (immediate _) (mul_rep (immediate _) (immediate _)) _ he
  · by_cases h6 : i=6
    · simp only [mixedCoefficient,h5,h6,if_neg,if_pos] at he
      simp only [mix,h5,h6,if_neg,if_pos]
      have h1 : Represents (some oneAddr) (1:ℝ) := by
        have f : v oneAddr=1 := by exact_mod_cast literal_V (i:=oneAddr) 1 (by decide +kernel) (by decide +kernel)
        rw [←f]
        exact immediate _
      exact mul_rep (add_rep h1 (immediate _)) (immediate _) _ he
    · simp only [mixedCoefficient,h5,h6,if_neg] at he
      simpa [mix,h5,h6] using congrArg v (Option.some.inj he).symm

private theorem mixCoeff0 (i : Nat) (hi : i<7) :
    v ((mixBIds[i]!)[0]!)=0 := by
  have check : (List.range 7).all (fun j=>decide ((mixBIds[j]!)[0]! = zeroId))=true :=
    by decide +kernel
  rw [_root_.of_decide_eq_true (memberTrue check hi),zero_V]

private theorem mixCoeff_succ (i j : Nat) (hi : i<7) (hj : j<5) :
    v ((mixBIds[i]!)[j+1]!) =
      mix (v mixAddr) (fun k=>coefficient (v wAddr) Inv.inv k j) i := by
  rw [mixCoeff i (j+1) hi (by omega)]
  unfold mix
  by_cases h5 : i=5
  · simp [h5,rawCoeff 5 j (by decide) hj,rawCoeff 6 j (by decide) hj]
  · by_cases h6 : i=6
    · simp [h5,h6,rawCoeff 6 j (by decide) hj]
    · simp [h5,h6,rawCoeff i j hi hj]

private theorem derivCoeff (i j : Nat) (hi : i<7) (hj : j<5) :
    v ((derivBIds[i]!)[j]!)=((j+1:Nat):ℝ)*v ((mixBIds[i]!)[j+1]!) := by
  have hh:=memberTrue deriv_gate hi
  have he:=_root_.of_decide_eq_true (memberTrue hh hj)
  have hr : Represents (arRef.lit (j+1) 1) (((j+1:Nat):ℝ)) := by
    simpa [arRef,arReal] using literal_rep ((j:ℤ)+1) 1
  exact mul_rep hr (immediate _) _ he

noncomputable def BReal (i : Nat) (x : ℝ) : ℝ :=
   ev arReal x ((mixBIds[i]!).toList.map v)
noncomputable def DReal (i : Nat) (x : ℝ) : ℝ :=
   ev arReal x ((derivBIds[i]!).toList.map v)

private theorem BList (i : Nat) (hi : i<7) :
    (mixBIds[i]!).toList.map v =
    [v (mixBIds[i]!)[0]!,v (mixBIds[i]!)[1]!,v (mixBIds[i]!)[2]!,
      v (mixBIds[i]!)[3]!,v (mixBIds[i]!)[4]!,v (mixBIds[i]!)[5]!] := by
  have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem DList (i : Nat) (hi : i<7) :
    (derivBIds[i]!).toList.map v =
    [v (derivBIds[i]!)[0]!,v (derivBIds[i]!)[1]!,v (derivBIds[i]!)[2]!,
      v (derivBIds[i]!)[3]!,v (derivBIds[i]!)[4]!] := by
  have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem rowB (i : Nat) (hi : i<7) (x : ℝ) :
    BReal i x=mix (v mixAddr) (rowValue (v wAddr) Inv.inv x) i := by
  rw [BReal,BList i hi]
  simp only [ev,arReal,mixCoeff0 i hi,
    mixCoeff_succ i 0 hi (by decide),
    mixCoeff_succ i 1 hi (by decide),
    mixCoeff_succ i 2 hi (by decide),
    mixCoeff_succ i 3 hi (by decide),
    mixCoeff_succ i 4 hi (by decide)]
  by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp [mix,h5,h6,rowValue] <;> ring

private theorem rowD (i : Nat) (hi : i<7) (x : ℝ) :
    DReal i x=mix (v mixAddr) (rowDerivative (v wAddr) Inv.inv x) i := by
  rw [DReal,DList i hi]
  simp only [ev,arReal,derivCoeff i 0 hi (by decide),derivCoeff i 1 hi (by decide),
    derivCoeff i 2 hi (by decide),derivCoeff i 3 hi (by decide),derivCoeff i 4 hi (by decide),
    mixCoeff_succ i 0 hi (by decide),mixCoeff_succ i 1 hi (by decide),
    mixCoeff_succ i 2 hi (by decide),mixCoeff_succ i 3 hi (by decide),
    mixCoeff_succ i 4 hi (by decide)]
  by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp [mix,h5,h6,rowDerivative] <;> norm_num <;> ring

private theorem sum7Congr (a b : Nat→ℝ) (h : ∀ i<7, a i=b i) :
    sum7 a=sum7 b := by
  unfold sum7
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
      h 4 (by decide),h 5 (by decide),h 6 (by decide)]

theorem BReal_sum (x : ℝ) : sum7 (fun i=>BReal i x)=x := by
  rw [sum7Congr _ _ (fun i hi => rowB i hi x)]
  exact mixed_values_sum _ _ _ _ sourceUnits

theorem DReal_sum (x : ℝ) : sum7 (fun i=>DReal i x)=1 := by
  rw [sum7Congr _ _ (fun i hi => rowD i hi x)]
  exact mixed_derivatives_sum _ _ _ _ sourceUnits

#print axioms BReal_sum
#print axioms DReal_sum
end ERKPhysical.ClockMesh

