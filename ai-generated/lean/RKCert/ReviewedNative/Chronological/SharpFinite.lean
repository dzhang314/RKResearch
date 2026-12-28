module
public import RKCert.ReviewedNative.Chronological.GlobalFinish
public import RKCert.ReviewedNative.Chronological.SmallArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- Fixed-accuracy global lower bound. The only size assumptions are
explicit elementary inequalities in the order. No sign requirement
on tableau coefficients, and no strict-triangularity requirement. -/
theorem paidWord_sharp_stage_finite_cubic {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b)
    (hA : A.IsLowerTriangular) (h B : ℕ) (hh : 120≤h)
    (hB : h≤B) (hBig : scaleGroup h≤B) (hscale : 32*scaleGroup h*h*h*h≤B)
    (hp : 0<p) (hc : scaleCells h+1≤p)
    (hAreaPos : 0<visibleRootSum p) (harea : h*h*p≤visibleRootSum p)
    (hdiscard : 8*h*B^3+h*scaleGroup h*Nat.sqrt p≤visibleRootSum p) :
    (1-120/(h:ℚ))*(visibleRootSum p:ℚ)≤(n:ℚ) := by
  let D := paidWordDefect A b p
  let V := acWordSpace A
  let G := scaleGroup h
  let q := p-1
  let qg := q/G
  let areaN := visibleRootSum p
  let S : ℚ := areaN
  let η : ℚ := 1/(h:ℚ)
  let marks := fun u=>windowMarks D V (u*G) (u*G+G)
  let Jg := keptGroups p h B G qg marks
  let s := fun u : ↥Jg=>Nat.sqrt (visiblePop p (u.val*G))
  let w := scaleWindows h
  have hhp : 0<(h:ℚ) := Nat.cast_pos.mpr (by omega)
  have hη : 0<η := one_div_pos.mpr hhp
  have hη1 : η≤1 := (div_le_iff₀ hhp).mpr (by norm_num; exact_mod_cast (show 1≤h by omega))
  have hS : 0<S := Nat.cast_pos.mpr hAreaPos
  have hw : 0<(w:ℚ) := Nat.cast_pos.mpr (scaleWindows_pos h)
  have hG : 0<G := scaleGroup_pos h (by omega)
  have hD : Monotone D := paidWordDefect_mono
  have hV : Monotone V := fun _ _ h=>acWordSpace_mono A h
  have hDV : ∀ j,D j≤V j := paidWordDefect_le
  by_cases hn : n≤areaN
  · have hnS : (n:ℚ)≤S := by change (n:ℚ)≤(areaN:ℚ); exact_mod_cast hn
    have hqg : qg*G≤q := by
      have he := Nat.mul_div_le q G
      rw [Nat.mul_comm] at he
      exact he
    have hfit (u : ℕ) (hu : u∈Jg) : u*G+G≤q := by
      have hu' := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      have he := Nat.mul_le_mul_right G (Nat.succ_le_of_lt hu')
      rw [Nat.succ_mul] at he
      exact he.trans hqg
    have hlarge (u : ↥Jg) : 32*G*h*h*h≤s u :=
      hscale.trans (Finset.mem_filter.mp u.property).2.1
    have hsc (u : ↥Jg) := large_group_scale G h (s u) hG (by omega) (hlarge u)
    have hmark (u : ↥Jg) : 16*h*h*marks u.val≤visiblePop p (u.val*G) :=
      (Finset.mem_filter.mp u.property).2.2
    have hsp (u : ↥Jg) : 0<(s u:ℚ) := Nat.cast_pos.mpr (by have := (hsc u).1; omega)
    have hcard (j : ℕ) (hj : j<p) : (activePositions (D j) (V j)).card=visiblePop p j :=
      paidWord_active_card hord j hj
    have ha (u : ↥Jg) : s u*s u≤(activePositions (D (u.val*G)) (V (u.val*G))).card := by
      rw [hcard _ (by have := hfit u.val u.property; omega)]
      exact Nat.sqrt_le _
    have ha2 (u : ↥Jg) : (activePositions (D (u.val*G)) (V (u.val*G))).card≤2*(s u)^2 := by
      rw [hcard _ (by have := hfit u.val u.property; omega)]
      exact root_population_twice _ _ rfl (by have := (hsc u).1; omega)
    let Q : ∀ u : ↥Jg,ScheduledGroup ℚ D V (u.val*G) h (s u) := fun u=>
      Classical.choice (scheduledGroup_exists hord hA (u.val*G) h (by omega) (hsc u).1
        (by have := hfit u.val u.property; omega) hc)
    have hd (j : Fin q) : 0<visiblePop p j.val := by
      unfold visiblePop
      have := j.isLt
      omega
    obtain ⟨N,R,hR,hN,L,hL⟩ := mesh_exists_radius (fun j : Fin q=>visiblePop p j.val) hd h (by omega)
    let H := fun u : ↥Jg=>fun k : Fin (Q u).blocks=>(Q u).blockWeight L R η S k
    let Hr := rankWeight D V L R η S
    let Y := ∑ u : ↥Jg,((Q u).Yraw:ℚ)/(s u:ℚ)/(w:ℚ)
    let P := ∑ u : ↥Jg,(Q u).Praw (H u)/(w:ℚ)
    let U := ∑ u : ↥Jg,(Q u).Uraw (H u)/(w:ℚ)
    let M := Fintype.card (MarkAtom D V 0 q)
    let base := ∑ u : ↥Jg,G*s u
    let mass := ∑ u : ↥Jg,marks u.val
    have hmass : mass≤2*n := by
      change (∑ u : ↥Jg,marks u.val)≤_
      rw [Finset.sum_coe_sort Jg marks]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Nat.zero_le _)).trans ?_
      change (∑ u∈Finset.range qg,windowMarks D V (u*G) (u*G+G))≤_
      rw [gradeGroups_marks_sum D V hD hV]
      exact windowMarks_le_twice_stages D V _ _
    have hM : M≤2*n := by
      unfold M
      rw [markAtom_card D V hD hV]
      exact windowMarks_le_twice_stages D V _ _
    have hMF : (M:ℚ)≤2*S := by
      have he : (M:ℚ)≤2*(n:ℚ) := by exact_mod_cast hM
      linarith
    have hmassF : (mass:ℚ)≤2*S := by
      have he : (mass:ℚ)≤2*(n:ℚ) := by exact_mod_cast hmass
      linarith
    have hbase_le : base≤2*areaN := by
      change (∑ u : ↥Jg,groupBase p G u.val)≤_
      rw [Finset.sum_coe_sort Jg (groupBase p G)]
      exact keptGroupBase_le_twice_area p h B G qg marks hBig (by omega) (hqg.trans (Nat.sub_le _ _))
    have hbase_ge : h*areaN≤(h+1)*base+3*areaN := by
      have he := actual_kept_group_area_cubic D V hD hV p h B G (by omega) hG hp hB hBig hscale
      change h*areaN≤(h+1)*(∑ u∈Jg,groupBase p G u)+2*n+8*h*B^3+h*G*Nat.sqrt p at he
      rw [←Finset.sum_coe_sort Jg (groupBase p G)] at he
      change h*areaN≤(h+1)*base+2*n+8*h*B^3+h*G*Nat.sqrt p at he
      change 8*h*B^3+h*G*Nat.sqrt p≤areaN at hdiscard
      omega
    have hbaseF : (1-4/(h:ℚ))*S≤(base:ℚ) := by
      have he : (h:ℚ)*S≤((h:ℚ)+1)*(base:ℚ)+3*S := by
        change (h:ℚ)*(areaN:ℚ)≤((h:ℚ)+1)*(base:ℚ)+3*(areaN:ℚ)
        exact_mod_cast hbase_ge
      have he' : ((h:ℚ)+1)*((1-4/(h:ℚ))*S)≤((h:ℚ)-3)*S := by
        have h0 : 0≤4*S/(h:ℚ) := div_nonneg (mul_nonneg (by norm_num) hS.le) hhp.le
        calc
          _=((h:ℚ)-3)*S-4*S/(h:ℚ) := by field_simp <;> ring
          _≤_ := by linarith
      apply le_of_mul_le_mul_left _ (show (0:ℚ)<(h:ℚ)+1 by linarith)
      linarith
    have hH (u : ↥Jg) (k : Fin (Q u).blocks) : η≤H u k :=
      (Q u).blockWeight_lower L R η S hS.le k
    have hH3 (u : ↥Jg) (k : Fin (Q u).blocks) : H u k≤3 := by
      have he := (Q u).blockWeight_upper L R η S hS k
      change H u k≤η+(M:ℚ)/S at he
      have h2 : (M:ℚ)/S≤2 := (div_le_iff₀ hS).mpr hMF
      linarith
    have hHrank (j : ℕ) (i : Fin n) : 0<Hr j i := rankWeight_pos D V L R η S hη hS.le j i
    have hcompare (u : ↥Jg) (k : Fin (Q u).blocks) (j : ℕ) (i : Fin n)
        (hj : u.val*G≤j) (hj' : j<u.val*G+G)
        (hi : (Q u).cuts.cut k.val≤ i.val) (hi' : i.val<(Q u).cuts.cut (k.val+1)) :
        Hr j i≤H u k :=
      paidWord_group_rankWeight_le hord (u.val*G) h (s u) (Q u) (by omega) rfl (hlarge u) (hmark u)
        q (by omega) (hfit u.val u.property) L N R hN hR hL η S hS k j i hj hj' hi hi'
    have hC : 0≤P ∧ 0≤U ∧ Y^2≤P*U := by
      exact three_sums_sum Finset.univ _ _ _ (fun u _=>
        three_sums_average _ _ _ (w:ℚ) hw ((Q u).three_sums (H u)
          (Nat.cast_pos.mp (hsp u)) (fun k=>hη.trans_le (hH u k))))
    have hbaseCast : (G:ℚ)*(↑(∑ u : ↥Jg,s u):ℚ)=(base:ℚ) := by
      exact_mod_cast (show G*(∑ u : ↥Jg,s u)=base by rw [Finset.mul_sum])
    -- First global sum.
    have hYeach (u : ↥Jg) : (G:ℚ)*(s u:ℚ)-3*(marks u.val:ℚ)/(h:ℚ)≤
        ((Q u).Yraw:ℚ)/(s u:ℚ)/(w:ℚ) := by
      have he := (Q u).Y_scaled_lower hD hV hDV (by omega) (hsc u).2.1 (ha u)
      have he' : (h:ℚ)*((w:ℚ)*(s u:ℚ))*((G:ℚ)*(s u:ℚ))≤
          (h:ℚ)*((Q u).Yraw:ℚ)+3*((w:ℚ)*(s u:ℚ))*(marks u.val:ℚ) := by exact_mod_cast he
      apply (le_div_iff₀ hw).mpr
      apply (le_div_iff₀ (hsp u)).mpr
      apply le_of_mul_le_mul_right _ hhp
      rw [show (((G:ℚ)*(s u:ℚ)-3*(marks u.val:ℚ)/(h:ℚ))*(w:ℚ))*(s u:ℚ)*(h:ℚ)=
          (h:ℚ)*((w:ℚ)*(s u:ℚ))*((G:ℚ)*(s u:ℚ))-3*((w:ℚ)*(s u:ℚ))*(marks u.val:ℚ) by field_simp <;> ring]
      nlinarith only [he']
    have hY : (1-10/(h:ℚ))*S≤Y := by
      have he := Finset.sum_le_sum (s:=Finset.univ) (fun u _=>hYeach u)
      simp only [Finset.sum_sub_distrib,div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,← Nat.cast_sum] at he
      rw [hbaseCast] at he
      have he' : (base:ℚ)-3*(mass:ℚ)/(h:ℚ)≤Y := by
        simpa only [Y,mass,div_eq_mul_inv,← Finset.sum_mul] using he
      have hm : 3*(mass:ℚ)/(h:ℚ)≤6*S/(h:ℚ) := by
        apply div_le_div_of_nonneg_right _ hhp.le
        linarith
      calc
        _=(1-4/(h:ℚ))*S-6*S/(h:ℚ) := by ring
        _≤(base:ℚ)-3*(mass:ℚ)/(h:ℚ) := sub_le_sub hbaseF hm
        _≤Y := he'
    -- Second global sum.
    have hWT : (∑ u : ↥Jg,(Q u).weightedMarks (H u))≤2*S/(h:ℚ)+(n:ℚ)^2/S := by
      let f := markTentWeight D V L η S
      have hW := global_weightedMarks_le hD hV Jg h q s Q H hfit f
        (markTentWeight_nonneg L η S hη.le hS.le) (fun u i=>
          paidWord_group_markWeight_le hord (u.val*G) h (s u) (Q u) (by omega) rfl (hlarge u) (hmark u)
            q (by omega) (hfit u.val u.property) L N R hN hR hL η S hS i)
      have hW' := markTentWeight_total (D:=D) (V:=V) L η S hS
      change (∑ i,f i)≤(M:ℚ)*η+(M:ℚ)^2/(4*S) at hW'
      have hm : (M:ℚ)≤2*(n:ℚ) := by exact_mod_cast hM
      have h1 : (M:ℚ)*η≤2*S/(h:ℚ) := by
        calc
          _≤(2*S)*η := mul_le_mul_of_nonneg_right hMF hη.le
          _=_ := by dsimp [η]; ring
      have h2 : (M:ℚ)^2/(4*S)≤(n:ℚ)^2/S := by
        have he : (M:ℚ)^2≤4*(n:ℚ)^2 := by
          nlinarith only [mul_le_mul hm hm (Nat.cast_nonneg _) (by positivity : (0:ℚ)≤2*(n:ℚ))]
        apply (div_le_div_iff₀ (by positivity : (0:ℚ)<4*S) hS).mpr
        nlinarith only [mul_le_mul_of_nonneg_right he hS.le]
      exact hW.trans (hW'.trans (add_le_add h1 h2))
    have hP : P≤(n:ℚ)^2/S+50*S/(h:ℚ) := by
      have he := Finset.sum_le_sum (s:=Finset.univ) (fun u _=> (Q u).P_average_le (H u)
        (fun k=>hη.le.trans (hH u k)) (hH3 u) (by omega))
      simp only [Finset.sum_add_distrib,div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,← Nat.cast_sum] at he
      rw [mul_assoc (18:ℚ),hbaseCast] at he
      have he' : P≤18*(base:ℚ)/(h:ℚ)+(1+4/(h:ℚ))*(∑ u : ↥Jg,(Q u).weightedMarks (H u)) := by
        simpa only [P,w,div_eq_mul_inv,← Finset.sum_mul] using he
      have hb : (base:ℚ)≤2*S := by change (base:ℚ)≤2*(areaN:ℚ); exact_mod_cast hbase_le
      have h1 : 18*(base:ℚ)/(h:ℚ)≤36*S/(h:ℚ) := by
        apply div_le_div_of_nonneg_right _ hhp.le
        linarith
      have hn2 : (n:ℚ)^2/S≤S := by
        apply (div_le_iff₀ hS).mpr
        nlinarith only [mul_le_mul hnS hnS (Nat.cast_nonneg n : (0:ℚ)≤n) hS.le]
      have ht2 : 1/(h:ℚ)≤1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by exact_mod_cast (show 2≤h by omega))
      have h2 : (1+4/(h:ℚ))*(2*S/(h:ℚ)+(n:ℚ)^2/S)≤(n:ℚ)^2/S+14*S/(h:ℚ) := by
        have h3 : 8*S/((h:ℚ)^2)≤4*S/(h:ℚ) := by
          have he := mul_le_mul_of_nonneg_left ht2 (div_nonneg (mul_nonneg (by norm_num) hS.le) hhp.le : (0:ℚ)≤8*S/(h:ℚ))
          convert he using 1 <;> ring
        have h4 := mul_le_mul_of_nonneg_left hn2 (div_nonneg (by norm_num) hhp.le : (0:ℚ)≤4/(h:ℚ))
        calc
          _=(n:ℚ)^2/S+2*S/(h:ℚ)+8*S/(h:ℚ)^2+(4/(h:ℚ))*((n:ℚ)^2/S) := by ring
          _≤_ := by
            have h0 : 0≤S/(h:ℚ) := div_nonneg hS.le hhp.le
            ring_nf at h3 h4 h0 ⊢
            linarith only [h3,h4,h0]
      have h3 := mul_le_mul_of_nonneg_left hWT (add_nonneg (by norm_num) (div_nonneg (by norm_num) hhp.le) : (0:ℚ)≤1+4/(h:ℚ))
      calc
        P≤_ := he'
        _≤36*S/(h:ℚ)+((n:ℚ)^2/S+14*S/(h:ℚ)) := add_le_add h1 (h3.trans h2)
        _=_ := by ring
    -- Third global sum, using the same block weight and the wider mesh.
    let Jn := keptGrades Jg G
    let J : Finset (Fin q) := Finset.univ.filter (fun j=>j.val∈Jn)
    have hJn := keptGrades_subset hfit
    have hJcard : J.card≤q := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hJgcard : Jg.card*G≤q := keptGrades_card_le hfit
    have hLsmall (j : Fin q) (hj : j∈J) : L j≤R := by
      have hj' : j.val∈Jn := (Finset.mem_filter.mp hj).2
      obtain ⟨u,hu,hu1,hu2⟩ := keptGrades_mem.mp hj'
      have he := group_population_lower p (u*G) j.val G h (s ⟨u,hu⟩) rfl (hsc ⟨u,hu⟩).2.2.2.1
        (hsc ⟨u,hu⟩).2.2.2.2.2 hu1 (by omega)
      have he' := Nat.mul_le_mul_right (L j) he
      rw [hL j,hN] at he'
      exact Nat.le_of_mul_le_mul_left he' (Nat.mul_pos (by omega) (by omega))
    have hnorm := paidWord_normalized_U_sum hord hp h (by omega) S hS J L N R hN hR hL hLsmall hMF
    change (∑ j∈J,normalizedGradeU D V L R η S j.val)≤(h:ℚ)*(J.card:ℚ)+S*(1+14/(h:ℚ)) at hnorm
    have hUeach (u : ↥Jg) : (Q u).Uraw (H u)/(w:ℚ)≤
        2*(h:ℚ)*(G:ℚ)+(marks u.val:ℚ)/(h:ℚ)+
        (1+1/(h:ℚ))*(∑ j∈Finset.range G,normalizedGradeU D V L R η S (u.val*G+j)) := by
      have he := paidWord_group_U_average hord (u.val*G) h (s u) (Q u) (by omega) (Nat.cast_pos.mp (hsp u))
        (by have := hfit u.val u.property; omega) (ha2 u) (hsc u).2.2.1
        (H u) Hr (hH u) hHrank (hcompare u)
      refine he.trans ?_
      change 2*(h:ℚ)*(G:ℚ)+(marks u.val:ℚ)/(h:ℚ)+
        (∑ j∈Finset.range G,∑ i∈activePositions (D (u.val*G+j)) (V (u.val*G+j)),
          (markImbalance D V (u.val*G+j) (i.val+1):ℚ)/((s u:ℚ)^2*Hr (u.val*G+j) i))≤_
      apply add_le_add_right
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact grade_U_le_normalized hord (u.val*G+j) h (s u)
        (by have := hfit u.val u.property; omega) (by omega) (Nat.cast_pos.mp (hsp u))
        (group_population_le p (u.val*G) (u.val*G+j) G h (s u) rfl
          (hsc u).2.2.2.1 (hsc u).2.2.2.2.1 (by omega) (by omega))
        L R η S hη hS.le
    have hU : U≤(1+28/(h:ℚ))*S := by
      have he := Finset.sum_le_sum (s:=Finset.univ) (fun u _=>hUeach u)
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
        div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,← Nat.cast_sum] at he
      have he' : U≤(Jg.card:ℚ)*(2*(h:ℚ)*(G:ℚ))+(mass:ℚ)/(h:ℚ)+
        (1+1/(h:ℚ))*(∑ u : ↥Jg,∑ j∈Finset.range G,normalizedGradeU D V L R η S (u.val*G+j)) := by
        simpa only [U,mass,div_eq_mul_inv,← Finset.sum_mul] using he
      rw [Finset.sum_coe_sort Jg (fun u=>∑ j∈Finset.range G,normalizedGradeU D V L R η S (u*G+j)),
        ←keptGrades_sum Jg G,←sum_fin_grade_filter Jn q hJn] at he'
      have hlinear : (h:ℚ)*(p:ℚ)≤S/(h:ℚ) := by
        apply (le_div_iff₀ hhp).mpr
        have he : (h:ℚ)*(h:ℚ)*(p:ℚ)≤S := by change (h:ℚ)*(h:ℚ)*(p:ℚ)≤(areaN:ℚ); exact_mod_cast harea
        nlinarith only [he]
      have hgc : (Jg.card:ℚ)*(G:ℚ)≤(p:ℚ) := by exact_mod_cast hJgcard.trans (Nat.sub_le _ _)
      have hjc : (J.card:ℚ)≤(p:ℚ) := by exact_mod_cast hJcard.trans (Nat.sub_le _ _)
      have h1 : (Jg.card:ℚ)*(2*(h:ℚ)*(G:ℚ))≤2*S/(h:ℚ) := by
        have he := mul_le_mul_of_nonneg_left hgc (by positivity : (0:ℚ)≤2*(h:ℚ))
        ring_nf at he hlinear ⊢
        linarith only [he,hlinear]
      have h2 : (mass:ℚ)/(h:ℚ)≤2*S/(h:ℚ) := div_le_div_of_nonneg_right hmassF hhp.le
      have h3 : (∑ j∈J,normalizedGradeU D V L R η S j.val)≤S*(1+15/(h:ℚ)) := by
        have he := mul_le_mul_of_nonneg_left hjc hhp.le
        calc
          _≤(h:ℚ)*(J.card:ℚ)+S*(1+14/(h:ℚ)) := hnorm
          _≤S/(h:ℚ)+S*(1+14/(h:ℚ)) := add_le_add_left (he.trans hlinear) _
          _=_ := by ring
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℚ)≤1+1/(h:ℚ))
      have ht2 : 1/(h:ℚ)≤1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by exact_mod_cast (show 2≤h by omega))
      have h5 : 15*S/(h:ℚ)^2≤8*S/(h:ℚ) := by
        have he := mul_le_mul_of_nonneg_left ht2 (div_nonneg (mul_nonneg (by norm_num) hS.le) hhp.le : (0:ℚ)≤15*S/(h:ℚ))
        calc
          _≤(15*S/(h:ℚ))*(1/2) := by convert he using 1 <;> ring
          _≤_ := by have h0 := div_nonneg hS.le hhp.le; ring_nf at h0 ⊢; linarith only [h0]
      have h6 : (1+1/(h:ℚ))*(S*(1+15/(h:ℚ)))≤S+24*S/(h:ℚ) := by
        calc
          _=S+16*S/(h:ℚ)+15*S/(h:ℚ)^2 := by ring
          _≤_ := by ring_nf at h5 ⊢; linarith only [h5]
      change U≤(Jg.card:ℚ)*(2*(h:ℚ)*(G:ℚ))+(mass:ℚ)/(h:ℚ)+
        (1+1/(h:ℚ))*(∑ j∈J,normalizedGradeU D V L R η S j.val) at he'
      calc
        U≤_ := he'
        _≤2*S/(h:ℚ)+2*S/(h:ℚ)+(S+24*S/(h:ℚ)) := add_le_add (add_le_add h1 h2) (h4.trans h6)
        _=_ := by ring
    exact three_sums_finish h hh S n Y P U hS (Nat.cast_nonneg _) hnS hY hP hU hC.1 hC.2.1 hC.2.2
  · have h' : S≤(n:ℚ) := by change (areaN:ℚ)≤(n:ℚ); exact_mod_cast (show areaN≤n by omega)
    have h0 : 0≤120/(h:ℚ) := div_nonneg (by norm_num) hhp.le
    change (1-120/(h:ℚ))*S≤_
    nlinarith only [h',mul_nonneg h0 hS.le]

/-- The original conservative fixed-accuracy statement is retained as
a corollary of the improved cubic discarded-area estimate. -/
theorem paidWord_sharp_stage_finite {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b)
    (hA : A.IsLowerTriangular) (h B : ℕ) (hh : 120≤h)
    (hB : h≤B) (hBig : scaleGroup h≤B) (hscale : 32*scaleGroup h*h*h*h≤B)
    (hp : 0<p) (hc : scaleCells h+1≤p)
    (hAreaPos : 0<visibleRootSum p) (harea : h*h*p≤visibleRootSum p)
    (hdiscard : h*(2*B*B)*(scaleGroup h*(B+scaleGroup h))+h*scaleGroup h*Nat.sqrt p≤visibleRootSum p) :
    (1-120/(h:ℚ))*(visibleRootSum p:ℚ)≤(n:ℚ) := by
  let G := scaleGroup h
  have hG : 4≤G := by
    unfold G scaleGroup
    have hT : 27<scaleT h := scaleT_pos h (by omega)
    have hW := scaleWindows_pos h
    have he := Nat.le_mul_of_pos_left (scaleT h) hW
    omega
  have hGB : 4*B≤G*(B+G) := by
    calc
      4*B≤G*B := Nat.mul_le_mul_right _ hG
      _≤G*(B+G) := Nat.mul_le_mul_left _ (by omega)
  have h' : 8*h*B^3≤h*(2*B*B)*(G*(B+G)) := by
    calc
      _=h*(2*B*B)*(4*B) := by ring
      _≤_ := Nat.mul_le_mul_left _ hGB
  exact paidWord_sharp_stage_finite_cubic hord hA h B hh hB hBig hscale hp hc hAreaPos harea
    ((Nat.add_le_add_right h' _).trans hdiscard)

end
end RKResearch.Certified.Graded.Chronological
