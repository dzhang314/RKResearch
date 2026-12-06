module

public import RKCert.NearOrder.ExactSpineWindow

@[expose] public section

/-! Exact sparse order-p obstruction: only j ≤ 3 and the top four grades
of A^r C^j A^k 1 are used. All unit cancellations hold in a ring. -/

namespace RKCert.NearOrder
open RKCert.Paired
open Module
open scoped BigOperators

variable {R : Type*} [CommRing R] {s p : ℕ}

private theorem diag_const_one (v : Vec R s) : diag (fun _ => (1:R)) v=v := by
  ext i
  simp only [diag_apply,one_mul]

private theorem riseScalar_zero (x : R) : riseScalar x 0=1 := rfl
private theorem riseScalar_one (x : R) : riseScalar x 1=x+1 := by
  simp [riseScalar]
private theorem riseScalar_two (x : R) : riseScalar x 2=(x+1)*(x+1+1) := by
  simp [riseScalar]
private theorem riseScalar_three (x : R) :
    riseScalar x 3=(x+1)*(x+1+1)*(x+1+2) := by
  simp [riseScalar]; ring
private theorem fallScalar_zero (x : R) : fallScalar x 0=1 := rfl
private theorem fallScalar_one (x : R) : fallScalar x 1=x := by
  simp [fallScalar]
private theorem fallScalar_two (x : R) : fallScalar x 2=x*(x-1) := by
  simp [fallScalar]
private theorem fallScalar_three (x : R) : fallScalar x 3=x*(x-1)*(x-2) := by
  simp [fallScalar]

/-- Abscissa extended by zero outside the physical stage range. This makes
the chronological induction use plain natural-number indices. -/
def clockAt (A : Fin s → Fin s → R) (k : ℕ) : R :=
  if hk:k < s then nodes A ⟨k,hk⟩ else 0

theorem clockAt_eq (A : Fin s → Fin s → R) (i : Fin s) :
    clockAt A i.val = nodes A i := by
  simp [clockAt, i.isLt]

theorem gapTwo_exact {A : Fin p → Fin p → R} {b : Vec R p}
    (ha : StrictLower A) (h : HasTopSpineOrder A b p)
    (hpu : IsUnit (p : R)) (k : ℕ) (hk : k+2 < p) :
    clockAt A k*(clockAt A (k+2)-1)=0 := by
  let M : Module.End R (Vec R p) := mat A
  let e : Vec R p := (M^k) 1
  let β := tallRow A b p (k+3)
  let c := nodes A
  let j : Fin p := ⟨k, by omega⟩
  let dIdx : Fin p := ⟨k+2,hk⟩
  let a := c j
  let d := c dIdx
  let i : R := (k:R)+1
  have he : ColumnFrom e j.val := by
    have hh := mat_pow_from (v:=(1 : Vec R p)) (k:=0) ha
      (by intro z hz; omega) k
    simpa only [e,M,j,Nat.zero_add] using hh
  have hβ : RowThrough β (j.val+2) := by
    have hh := tallRow_through ha b (k+3) (by omega) (by omega)
    simpa only [β,j,show k+3-1=k+2 by omega] using hh
  have hwin : row β ((M^2) e)*row β (clockCut c d (clockCut c a e)) =
      row β (M (clockCut c a e))*row β (clockCut c d (M e)) :=
    gapTwoWindow ha c e β j hk he hβ

  have hP : row β ((M^2) e)=1 := by
    simpa only [M,e,β,diag_power_zero,diag_const_one,riseScalar_zero,fallScalar_zero,one_mul] using
      tallMoment_target h (k+3) 2 0 k 0 (by omega) (by decide) (by decide) (by omega)
  have hJ1 : row β (M (diag c e))=i := by
    simpa only [M,e,β,c,i,pow_one,diag_power_one,riseScalar_one,fallScalar_zero,mul_one] using
      tallMoment_target h (k+3) 1 1 k 0 (by omega) (by decide) (by decide) (by omega)
  have hJ0 : row β (M e)=(p:R) := by
    simpa only [M,e,β,pow_one,diag_power_zero,diag_const_one,riseScalar_zero,fallScalar_one,one_mul] using
      tallMoment_target h (k+3) 1 0 k 1 (by omega) (by decide) (by decide) (by omega)
  have hQ2 : row β (diag (fun z => c z^2) e)=i*(i+1) := by
    simpa only [e,β,c,i,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      riseScalar_two,fallScalar_zero,mul_one] using
      tallMoment_target h (k+3) 0 2 k 0 (by omega) (by decide) (by decide) (by omega)
  have hQ1 : row β (diag c e)=i*(p:R) := by
    simpa only [e,β,c,i,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      diag_power_one,riseScalar_one,fallScalar_one] using
      tallMoment_target h (k+3) 0 1 k 1 (by omega) (by decide) (by decide) (by omega)
  have hQ0 : row β e=(p:R)*((p:R)-1) := by
    simpa only [M,e,β,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      diag_power_zero,diag_const_one,riseScalar_zero,fallScalar_two,one_mul] using
      tallMoment_target h (k+3) 0 0 k 2 (by omega) (by decide) (by decide) (by omega)
  have hm : M e=(M^(k+1)) 1 := by
    dsimp [e]
    rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
  have hL1 : row β (diag c (M e))=i+1 := by
    rw [hm]
    simpa only [M,β,c,i,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      diag_power_one,riseScalar_one,fallScalar_zero,mul_one,Nat.cast_add,Nat.cast_one] using
      tallMoment_target h (k+3) 0 1 (k+1) 0 (by omega) (by decide) (by decide) (by omega)
  have hJ : row β (M (clockCut c a e))=i-(p:R)*a := by
    rw [clockCut_one_expand]
    simp only [map_sub,map_smul,smul_eq_mul]
    rw [hJ1,hJ0]; ring
  have hQ : row β (clockCut c d (clockCut c a e)) =
      i*(i+1)-(p:R)*i*(a+d)+(p:R)*((p:R)-1)*a*d := by
    rw [clockCut_two_expand]
    simp only [map_add,map_sub,map_smul,smul_eq_mul]
    rw [hQ2,hQ1,hQ0]; ring
  have hL : row β (clockCut c d (M e))=(i+1)-(p:R)*d := by
    rw [clockCut_one_expand]
    simp only [map_sub,map_smul,smul_eq_mul]
    rw [hL1,hJ0]; ring
  rw [hP,hQ,hJ,hL,one_mul] at hwin
  have hz := rawClock2 hpu hwin.symm
  simpa only [clockAt,dif_pos (by omega : k < p),dif_pos hk,a,d,c,j,dIdx] using hz

theorem gapThree_exact {A : Fin p → Fin p → R} {b : Vec R p}
    (ha : StrictLower A) (h : HasTopSpineOrder A b p)
    (hfac : IsUnit (p.factorial : R)) (k : ℕ) (hk : k+3 < p)
    (hmid : clockAt A (k+1)*(clockAt A (k+3)-1)=0) :
    clockAt A k*(clockAt A (k+3)-1)=0 := by
  let M : Module.End R (Vec R p) := mat A
  let e : Vec R p := (M^k) 1
  let β := tallRow A b p (k+4)
  let c := nodes A
  let j : Fin p := ⟨k, by omega⟩
  let j' : Fin p := ⟨k+1, by omega⟩
  let dIdx : Fin p := ⟨k+3,hk⟩
  let a := c j
  let f := c j'
  let d := c dIdx
  let i : R := (k:R)+1
  have he : ColumnFrom e j.val := by
    have hh := mat_pow_from (v:=(1 : Vec R p)) (k:=0) ha
      (by intro z hz; omega) k
    simpa only [e,M,j,Nat.zero_add] using hh
  have hβ : RowThrough β (j.val+3) := by
    have hh := tallRow_through ha b (k+4) (by omega) (by omega)
    simpa only [β,j,show k+4-1=k+3 by omega] using hh
  have hwin :
      row β ((M^3) e)*row β (clockCut c d (clockCut c f (clockCut c a e))) =
      row β (M (clockCut c f (clockCut c a e))) *
      row β (clockCut c d ((M^2) e)) :=
    gapThreeWindow ha c e β j hk he hβ

  have hP : row β ((M^3) e)=1 := by
    simpa only [M,e,β,diag_power_zero,diag_const_one,riseScalar_zero,fallScalar_zero,one_mul] using
      tallMoment_target h (k+4) 3 0 k 0 (by omega) (by decide) (by decide) (by omega)
  have hJ2 : row β (M (diag (fun z=>c z^2) e))=i*(i+1) := by
    simpa only [M,e,β,c,i,pow_one,riseScalar_two,fallScalar_zero,mul_one] using
      tallMoment_target h (k+4) 1 2 k 0 (by omega) (by decide) (by decide) (by omega)
  have hJ1 : row β (M (diag c e))=i*(p:R) := by
    simpa only [M,e,β,c,i,pow_one,diag_power_one,riseScalar_one,fallScalar_one] using
      tallMoment_target h (k+4) 1 1 k 1 (by omega) (by decide) (by decide) (by omega)
  have hJ0 : row β (M e)=(p:R)*((p:R)-1) := by
    simpa only [M,e,β,pow_one,diag_power_zero,diag_const_one,riseScalar_zero,fallScalar_two,one_mul] using
      tallMoment_target h (k+4) 1 0 k 2 (by omega) (by decide) (by decide) (by omega)
  have hQ3 : row β (diag (fun z=>c z^3) e)=i*(i+1)*(i+2) := by
    simpa only [e,β,c,i,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      riseScalar_three,fallScalar_zero,mul_one] using
      tallMoment_target h (k+4) 0 3 k 0 (by omega) (by decide) (by decide) (by omega)
  have hQ2 : row β (diag (fun z=>c z^2) e)=i*(i+1)*(p:R) := by
    simpa only [e,β,c,i,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      riseScalar_two,fallScalar_one] using
      tallMoment_target h (k+4) 0 2 k 1 (by omega) (by decide) (by decide) (by omega)
  have hQ1 : row β (diag c e)=i*((p:R)*((p:R)-1)) := by
    simpa only [e,β,c,i,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      diag_power_one,riseScalar_one,fallScalar_two] using
      tallMoment_target h (k+4) 0 1 k 2 (by omega) (by decide) (by decide) (by omega)
  have hQ0 : row β e=(p:R)*((p:R)-1)*((p:R)-2) := by
    simpa only [M,e,β,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      diag_power_zero,diag_const_one,riseScalar_zero,fallScalar_three,one_mul] using
      tallMoment_target h (k+4) 0 0 k 3 (by omega) (by decide) (by decide) (by omega)
  have hm : (M^2) e=(M^(k+2)) 1 := by
    dsimp [e,M]
    rw [matPow_comp, Nat.add_comm 2 k]
  have hL1 : row β (diag c ((M^2) e))=i+2 := by
    rw [hm]
    have ht := tallMoment_target h (k+4) 0 1 (k+2) 0 (by omega) (by decide) (by decide) (by omega)
    have heq : (((k+2:ℕ):R)+1)=i+2 := by dsimp [i]; push_cast; ring
    simpa only [M,β,c,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      diag_power_one,riseScalar_one,fallScalar_zero,mul_one,heq] using ht
  have hL0 : row β ((M^2) e)=(p:R) := by
    simpa only [M,e,β,diag_power_zero,diag_const_one,riseScalar_zero,fallScalar_one,one_mul] using
      tallMoment_target h (k+4) 2 0 k 1 (by omega) (by decide) (by decide) (by omega)
  have hJ : row β (M (clockCut c f (clockCut c a e))) =
      i*(i+1)-(p:R)*i*(a+f)+(p:R)*((p:R)-1)*a*f := by
    rw [clockCut_two_expand]
    simp only [map_add,map_sub,map_smul,smul_eq_mul]
    rw [hJ2,hJ1,hJ0]; ring
  have hQ : row β (clockCut c d (clockCut c f (clockCut c a e))) =
      i*(i+1)*(i+2)-(p:R)*i*(i+1)*(a+f+d)+
       (p:R)*((p:R)-1)*i*(a*f+a*d+f*d)-(p:R)*((p:R)-1)*((p:R)-2)*a*f*d := by
    rw [clockCut_three_expand]
    simp only [map_add,map_sub,map_smul,smul_eq_mul]
    rw [hQ3,hQ2,hQ1,hQ0]; ring
  have hL : row β (clockCut c d ((M^2) e))=(i+2)-(p:R)*d := by
    rw [clockCut_one_expand]
    simp only [map_sub,map_smul,smul_eq_mul]
    rw [hL1,hL0]; ring
  rw [hP,hQ,hJ,hL,one_mul] at hwin
  have hpunit : IsUnit (p:R) := natUnitOfFactorial hfac (by omega) le_rfl
  have hiunit : IsUnit i := by
    have hu := natUnitOfFactorial (n:=k+1) hfac (by omega) (by omega)
    simpa only [i,Nat.cast_add,Nat.cast_one] using hu
  have hfmid : f*(d-1)=0 := by
    simpa only [clockAt,dif_pos (by omega : k+1 < p),dif_pos hk,f,d,c,j',dIdx] using hmid
  have hz := rawClock3 hpunit hiunit hfmid hwin.symm
  simpa only [clockAt,dif_pos (by omega : k < p),dif_pos hk,a,d,c,j,dIdx] using hz

theorem topSpine_chain {A : Fin s → Fin s → R} {b : Vec R s}
    (h : HasTopSpineOrder A b p) (hp : 1 ≤ p) :
    (p.factorial:R)*row b (((mat A : Module.End R (Vec R s))^(p-1)) 1)=1 := by
  simpa only [spineMoment,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
    diag_power_zero,diag_const_one,riseScalar_zero,fallScalar_zero,one_mul] using
    spineMoment_targetDeficit h 0 0 (p-1) 0 (by decide) (by decide) (by omega)

theorem secondClock_unit {A : Fin p → Fin p → R} {b : Vec R p}
    (ha : StrictLower A) (h : HasTopSpineOrder A b p) (hp : 2 ≤ p) :
    IsUnit (clockAt A 1) := by
  let j : Fin p := ⟨1,by omega⟩
  let i : Fin p := ⟨p-1,by omega⟩
  have hc : ColumnFrom (nodes A) 1 := by
    intro z hz
    unfold nodes
    apply Finset.sum_eq_zero
    intro w _
    exact ha z w (by omega)
  have hb : RowThrough b i.val := by
    intro z hz
    have hzp := z.isLt
    dsimp [i] at hz
    omega
  have hdiag : diag (nodes A) (1 : Vec R p)=nodes A := by
    ext z
    simp only [diag_apply,Pi.one_apply,mul_one]
  have hchain : (p.factorial:R) *
      row b (((mat A : Module.End R (Vec R p))^(p-2)) (nodes A))=1 := by
    simpa only [spineMoment,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      diag_power_one,hdiag,riseScalar_one,fallScalar_zero,mul_one,Nat.cast_zero,zero_add] using
      spineMoment_targetDeficit h (p-2) 1 0 0 (by decide) (by decide) (by omega)
  have hf := localPair_factor (u:=b) (v:=nodes A) (i:=i) (j:=j) ha hb hc
    (by dsimp [i,j] <;> omega)
  rw [show i.val-j.val=p-2 by dsimp [i,j] <;> omega] at hf
  rw [hf] at hchain
  rw [clockAt,dif_pos (by omega : 1 < p)]
  apply IsUnit.of_mul_eq_one ((p.factorial:R)*b i*path A j.val (p-2))
  calc
    _ = (p.factorial:R)*(b i*path A j.val (p-2)*nodes A j) := by
        change nodes A j*(_ : R)=_
        ring
    _ = 1 := hchain

theorem exactTopSpine_impossible [Nontrivial R] {A : Fin p → Fin p → R}
    {b : Vec R p} (ha : StrictLower A) (h : HasTopSpineOrder A b p) (hp : 5 ≤ p) :
    False := by
  have hfac : IsUnit (p.factorial:R) := IsUnit.of_mul_eq_one _ (topSpine_chain h (by omega))
  have hpunit : IsUnit (p:R) := natUnitOfFactorial hfac (by omega) le_rfl
  have hc : IsUnit (clockAt A 1) := secondClock_unit ha h (by omega)
  have h2 (k : ℕ) (hk : k+2 < p) : clockAt A k*(clockAt A (k+2)-1)=0 :=
    gapTwo_exact ha h hpunit k hk
  have h3 : clockAt A 1*(clockAt A 4-1)=0 := by
    exact gapThree_exact ha h hfac 1 (by omega) (h2 2 (by omega))
  have hterm := terminalClocks p hp (clockAt A) hc h2 h3
  let e : Vec R p := ((mat A : Module.End R (Vec R p))^(p-2)) 1
  have he : ColumnFrom e (p-2) := by
    simpa only [e,Nat.zero_add] using mat_pow_from (v:=(1 : Vec R p)) (k:=0)
      ha (by intro z hz; omega) (p-2)
  have hdiag : diag (nodes A) e=e := by
    ext i
    by_cases hi : i.val < p-2
    · simp only [diag_apply,he i hi,mul_zero]
    · have hc' : nodes A i=1 := by
        rw [← clockAt_eq]
        exact hterm i.val (by omega) i.isLt
      rw [diag_apply,hc',one_mul]
  have hTop' := spineMoment_targetDeficit h 0 1 (p-2) 0 (by decide) (by decide) (by omega)
  have hTop : (p.factorial:R)*row b (diag (nodes A) e)=(p:R)-1 := by
    have ht : (p.factorial:R)*row b (diag (nodes A) e)=((p-2:ℕ):R)+1 := by
      simpa only [spineMoment,e,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
        diag_power_one,riseScalar_one,fallScalar_zero,mul_one] using hTop'
    rw [ht,Nat.cast_sub (by omega : 2 ≤ p)]
    ring
  have hLower : (p.factorial:R)*row b e=(p:R) := by
    simpa only [spineMoment,e,pow_zero,Module.End.one_eq_id,LinearMap.id_apply,
      diag_power_zero,diag_const_one,riseScalar_zero,fallScalar_one,one_mul] using
      spineMoment_targetDeficit h 0 0 (p-2) 1 (by decide) (by decide) (by omega)
  rw [hdiag] at hTop
  have heq : (p:R)-1=(p:R) := hTop.symm.trans hLower
  have hone : (1:R)=0 := by
    calc
      _ = (p:R)-((p:R)-1) := by ring
      _ = (p:R)-(p:R) := by rw [heq]
      _ = 0 := sub_self _
  exact one_ne_zero hone

/-- The sparse conditions imply the same p+1 stage floor as full order p. -/
theorem explicit_topSpine_stage_bound [Nontrivial R]
    {A : Fin s → Fin s → R} {b : Vec R s}
    (ha : StrictLower A) (h : HasTopSpineOrder A b p) (hp : 5 ≤ p) :
    p+1 ≤ s := by
  have hps : p ≤ s := by
    by_contra hsmall
    have hz : (((mat A : Module.End R (Vec R s))^(p-1)) 1)=0 := by
      have hfrom := mat_pow_from (v:=(1 : Vec R s)) (k:=0) ha
        (by intro z hz; omega) (p-1)
      ext i
      exact hfrom i (by have := i.isLt; omega)
    have hc := topSpine_chain h (by omega)
    rw [hz,map_zero,mul_zero] at hc
    exact zero_ne_one hc
  by_contra hstage
  have hs : s=p := by omega
  subst s
  exact exactTopSpine_impossible ha h hp

theorem explicit_order_spine_bound [Nontrivial R]
    {A : Fin s → Fin s → R} {b : Vec R s}
    (ha : StrictLower A) (h : HasTreeOrderAtLeast A b p) (hp : 5 ≤ p) :
    p+1 ≤ s :=
  explicit_topSpine_stage_bound ha (topSpine_of_treeOrder h) hp

end RKCert.NearOrder
