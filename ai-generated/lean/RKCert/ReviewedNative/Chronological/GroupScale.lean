module
public import RKCert.ReviewedNative.Chronological.KeptSmoothing
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module
open scoped Classical
noncomputable section

def visiblePop (p j : ℕ) : ℕ := min (j+1) (p-j)

theorem visiblePop_lipschitz (p i j : ℕ) (h : i≤j) :
    visiblePop p i≤visiblePop p j+(j-i) ∧ visiblePop p j≤visiblePop p i+(j-i) := by
  unfold visiblePop
  omega

theorem sqrt_step_le_add (m t : ℕ) : Nat.sqrt (m+t)≤Nat.sqrt m+t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he : Nat.sqrt (m+t+1)≤Nat.sqrt (m+t)+1 := by
      let s := Nat.sqrt (m+t)
      have hh := Nat.lt_succ_sqrt (m+t)
      change m+t < (s+1)*(s+1) at hh
      have hsq : (s+1+1)*(s+1+1)=(s+1)*(s+1)+(2*s+3) := by ring
      have hx : m+t+1 < (s+1+1)*(s+1+1) := by rw [hsq]; omega
      exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hx)
    change Nat.sqrt (m+t+1)≤Nat.sqrt m+(t+1)
    omega

/-- On a group shorter than its initial root scale, all integer
root weights are within one of the initial root weight. -/
theorem group_root_close (p g j G : ℕ) (hgj : g≤j) (hj : j≤g+G)
    (hG : G≤Nat.sqrt (visiblePop p g)) :
    Nat.sqrt (visiblePop p j)≤Nat.sqrt (visiblePop p g)+1 ∧
      Nat.sqrt (visiblePop p g)≤Nat.sqrt (visiblePop p j)+1 := by
  let s := Nat.sqrt (visiblePop p g)
  have hpop := visiblePop_lipschitz p g j hgj
  have hsq := Nat.sqrt_le (visiblePop p g)
  have hsq' := Nat.lt_succ_sqrt (visiblePop p g)
  change s*s≤visiblePop p g at hsq
  change visiblePop p g < (s+1)*(s+1) at hsq'
  change G≤s at hG
  have h₁ : (s+2)*(s+2)=(s+1)*(s+1)+2*s+3 := by ring
  constructor
  · apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt.mpr
    change visiblePop p j < (s+2)*(s+2)
    rw [h₁]
    omega
  · by_cases hs : s=0
    · omega
    · have h₂ : s*s=(s-1)*(s-1)+(2*s-1) := by
        have hh : s=s-1+1 := by omega
        calc
          s*s=(s-1+1)*(s-1+1) := congrArg (fun x : ℕ=>x*x) hh
          _=(s-1)*(s-1)+2*(s-1)+1 := by ring
          _=_ := by omega
      have hh : (s-1)*(s-1)≤visiblePop p j := by rw [h₂] at hsq; omega
      have he := Nat.le_sqrt.mpr hh
      change s≤Nat.sqrt (visiblePop p j)+1
      omega

/-- An elementary summation identity for disjoint equal-length
grade groups. -/
theorem sum_grade_groups {M : Type*} [AddCommMonoid M] (f : ℕ→M) (G q : ℕ) :
    (∑ u∈Finset.range q,∑ j∈Finset.range G,f (u*G+j))=∑ j∈Finset.range (q*G),f j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ,ih,Nat.add_mul,one_mul,Finset.sum_range_add]

/-- Fixed-scale schedule. Unlike p-dependent choices this lets us
first prove the sharp asymptotic coefficient for every accuracy h,
then (if desired) optimize the quantitative error exponent. -/
def scaleT (h : ℕ) := 32*h
def scaleCells (h : ℕ) := 2*h*h+2
def scaleWindows (h : ℕ) := scaleCells h*h+1
def scaleGroup (h : ℕ) := scaleWindows h*scaleT h+scaleCells h*(scaleT h+2)

theorem scaleT_pos (h : ℕ) (hh : 0 < h) : 27 < scaleT h := by
  unfold scaleT
  omega

theorem scaleWindows_pos (h : ℕ) : 0 < scaleWindows h := by unfold scaleWindows; omega

theorem scaleGroup_pos (h : ℕ) (hh : 0 < h) : 0 < scaleGroup h := by
  unfold scaleGroup
  exact Nat.add_pos_left (Nat.mul_pos (scaleWindows_pos h) (by have := scaleT_pos h hh; omega)) _

/-- A finite form of the mean-fee estimate, with explicit constant.
The group length divided by the number of windows times 27-reserve
is at most 1+4/h. -/
theorem scale_fee_ratio (h : ℕ) (hh : 2≤h) :
    h*scaleGroup h≤(h+4)*(scaleWindows h*(scaleT h-27)) := by
  let T := scaleT h
  let C := scaleCells h
  let q := scaleWindows h
  have ht : 27≤T := by dsimp [T,scaleT]; omega
  have hq : C*h≤q := by dsimp [C,q,scaleWindows]; omega
  have hA : T+2≤33*h := by dsimp [T,scaleT]; omega
  have hC : h*(C*(T+2))≤q*(33*h) := by
    calc
      _=(C*h)*(T+2) := by ring
      _≤q*(33*h) := Nat.mul_le_mul hq hA
  have hD : 27*(h+4)*q≤81*h*q := by
    exact Nat.mul_le_mul_right q (by omega)
  have hE : q*(33*h)+81*h*q≤4*q*T := by
    dsimp only [T,scaleT]
    calc
      _=114*h*q := by ring
      _≤128*h*q := Nat.mul_le_mul_right q (by omega)
      _=_ := by ring
  have hsum : h*(C*(T+2))+27*(h+4)*q≤4*q*T := (Nat.add_le_add hC hD).trans hE
  have he : (T-27)+27=T := by omega
  have hf : h*(q*T+C*(T+2))+27*(h+4)*q≤(h+4)*q*(T-27)+27*(h+4)*q := by
    rw [show (h+4)*q*(T-27)+27*(h+4)*q=(h+4)*q*((T-27)+27) by ring,he]
    rw [Nat.mul_add]
    have hright : (h+4)*q*T=h*(q*T)+4*q*T := by ring
    rw [hright]
    omega
  change h*(q*T+C*(T+2))≤(h+4)*(q*(T-27))
  rw [← Nat.mul_assoc]
  omega

/-- With s=floor(sqrt(m)), a good group is partitioned into at most
3s/h blocks of at most hs active sites, including the last empty block. -/
theorem scale_block_count (m h : ℕ) (hh : 2≤h) (hs : 2*h≤Nat.sqrt m) :
    h*(m/(h*Nat.sqrt m)+1)≤3*Nat.sqrt m := by
  let s := Nat.sqrt m
  have hp : 0 < h*s := Nat.mul_pos (by omega) (by change 2*h≤s at hs; omega)
  have hm := Nat.lt_succ_sqrt m
  change m < (s+1)*(s+1) at hm
  change h*(m/(h*s)+1)≤3*s
  let q := m/(h*s)
  have hq : h*s*q≤m := Nat.mul_div_le _ _
  have hsq : (s+1)*(s+1)=s*s+2*s+1 := by ring
  have hu : h*q≤s+2 := by
    by_contra hn
    have hx := Nat.mul_le_mul_left s (show s+3≤h*q from by omega)
    have hy : s*(h*q)=h*s*q := by ring
    rw [hy,Nat.mul_add] at hx
    change 2*h≤s at hs
    omega
  change 2*h≤s at hs
  rw [Nat.mul_add,mul_one]
  change h*q+h≤3*s
  omega

/-- For s large compared to h, floor(s/h) is sufficient to cap the
number of cells per block by 2h²+2. -/
theorem scale_cell_count (s h m : ℕ) (hh : 0 < h) (hs : 2*h≤s) (hm : m≤h*s) :
    m/(s/h)+1≤scaleCells h := by
  let v := s/h
  have hv : 0 < v := Nat.div_pos (by omega) hh
  have hv2 : s≤2*h*v := by
    have he := Nat.div_add_mod s h
    have hr := Nat.mod_lt s hh
    have hvh : h≤h*v := by
      calc
        h=h*1 := by simp
        _≤h*v := Nat.mul_le_mul_left h hv
    change h*v+s%h=s at he
    rw [show 2*h*v=h*v+h*v by ring]
    omega
  have hh' : m≤(2*h*h)*v := hm.trans (by
    calc
      h*s≤h*(2*h*v) := Nat.mul_le_mul_left h hv2
      _=_ := by ring)
  have hq : m/v≤2*h*h := (Nat.div_le_iff_le_mul hv).mpr (by omega)
  change m/v+1≤scaleCells h
  unfold scaleCells
  omega


def groupWeight (p G u : ℕ) : ℕ :=
  ∑ j∈Finset.range G,Nat.sqrt (visiblePop p (u*G+j))

def groupBase (p G u : ℕ) : ℕ := G*Nat.sqrt (visiblePop p (u*G))

def keptGroups (p h B G q : ℕ) (marks : ℕ→ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun u=>B≤Nat.sqrt (visiblePop p (u*G)) ∧
    16*h*h*marks u≤visiblePop p (u*G))

theorem groupWeight_close (p G u : ℕ) (hG : G≤Nat.sqrt (visiblePop p (u*G))) :
    groupWeight p G u≤groupBase p G u+G ∧ groupBase p G u≤groupWeight p G u+G := by
  let s := Nat.sqrt (visiblePop p (u*G))
  have hh (j : ℕ) (hj : j∈Finset.range G) := group_root_close p (u*G) (u*G+j) G (by omega)
    (by have := Finset.mem_range.mp hj; omega) hG
  have h1 := Finset.sum_le_sum (fun j hj=>(hh j hj).1)
  have h2 := Finset.sum_le_sum (fun j hj=>(hh j hj).2)
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Finset.sum_add_distrib,mul_one,Nat.mul_add] at h1 h2
  exact ⟨h1,h2⟩

theorem groupWeight_small (p G u B : ℕ) (hB : Nat.sqrt (visiblePop p (u*G)) < B) :
    groupWeight p G u≤G*(B+G) := by
  have hh (j : ℕ) (hj : j∈Finset.range G) :
      Nat.sqrt (visiblePop p (u*G+j))≤B+G := by
    have hp := (visiblePop_lipschitz p (u*G) (u*G+j) (by omega)).2
    have hj' := Finset.mem_range.mp hj
    have hp' : visiblePop p (u*G+j)≤visiblePop p (u*G)+G := by omega
    exact (Nat.sqrt_le_sqrt hp').trans ((sqrt_step_le_add _ _).trans (by omega))
  have h := Finset.sum_le_sum hh
  simpa only [groupWeight,Finset.sum_const,Finset.card_range,smul_eq_mul] using h

theorem groupWeight_heavy (p h B G u M : ℕ) (hh : 0 < h)
    (hBig : G≤B) (hscale : 32*G*h*h*h≤B)
    (hB : B≤Nat.sqrt (visiblePop p (u*G))) (hheavy : visiblePop p (u*G)<16*h*h*M) :
    h*groupWeight p G u≤M := by
  let s := Nat.sqrt (visiblePop p (u*G))
  have hG : G≤s := hBig.trans hB
  have hweight := (groupWeight_close p G u hG).1
  change groupWeight p G u≤G*s+G at hweight
  by_cases hs : s=0
  · have : G=0 := by omega
    simp [groupWeight,this]
  · have h1 : 16*h*h*(h*groupWeight p G u)≤16*h*h*(h*(G*s+G)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left h hweight)
    have h2 : 16*h*h*(h*(G*s+G))≤(32*G*h*h*h)*s := by
      calc
        _=(16*G*h*h*h)*(s+1) := by ring
        _≤(16*G*h*h*h)*(2*s) := Nat.mul_le_mul_left _ (by omega)
        _=_ := by ring
    have h3 : (32*G*h*h*h)*s≤s*s := Nat.mul_le_mul_right s (hscale.trans hB)
    have h4 : s*s≤visiblePop p (u*G) := Nat.sqrt_le _
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left ((h1.trans (h2.trans (h3.trans h4))).trans_lt hheavy))

/-- Only O(B²) group starts have initial visible root smaller than B,
independently of the order p. -/
theorem smallGroups_card (p G q B : ℕ) (hG : 0 < G) (hq : q*G≤p) :
    ((Finset.range q).filter (fun u=>Nat.sqrt (visiblePop p (u*G)) < B)).card≤2*B*B := by
  let S := (Finset.range q).filter (fun u=>Nat.sqrt (visiblePop p (u*G)) < B)
  let L := (Finset.range q).filter (fun u=>u*G+1<B*B)
  let R := (Finset.range q).filter (fun u=>p-u*G<B*B)
  have hSL : S⊆L∪R := by
    intro u hu
    have he := Finset.mem_filter.mp hu
    have hh : visiblePop p (u*G)<B*B := Nat.sqrt_lt.mp he.2
    unfold visiblePop at hh
    have h' : u*G+1<B*B∨p-u*G<B*B := by omega
    rw [Finset.mem_union]
    rcases h' with hl|hr
    · exact Or.inl (Finset.mem_filter.mpr ⟨he.1,hl⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨he.1,hr⟩)
  have hL : L.card≤B*B := by
    rw [← Finset.card_range (B*B)]
    apply Finset.card_le_card_of_injOn (fun u=>u*G)
    · intro u hu
      apply Finset.mem_range.mpr
      change u*G<B*B
      have := (Finset.mem_filter.mp hu).2
      omega
    · intro i hi j hj he
      exact Nat.eq_of_mul_eq_mul_right hG he
  have hR : R.card≤B*B := by
    rw [← Finset.card_range (B*B)]
    apply Finset.card_le_card_of_injOn (fun u=>p-u*G)
    · intro u hu
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    · intro i hi j hj he
      have hiq := Nat.mul_le_mul_right G (Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
      have hjq := Nat.mul_le_mul_right G (Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
      have hh : i*G=j*G := by change p-i*G=p-j*G at he; omega
      exact Nat.eq_of_mul_eq_mul_right hG hh
  change S.card≤2*B*B
  rw [Nat.mul_assoc]
  have h := (Finset.card_le_card hSL).trans (Finset.card_union_le _ _)
  omega

/-- The dropped group accounting at any fixed scale. The constant
term is independent of order; heavy groups are charged solely to
their actual mark counts. -/
theorem kept_groups_weight_lower (p h B G q : ℕ) (marks : ℕ→ℕ)
    (hh : 2≤h) (hG : 0 < G) (hq : q*G≤p)
    (hB : h≤B) (hBig : G≤B) (hscale : 32*G*h*h*h≤B) :
    h*(∑ u∈Finset.range q,groupWeight p G u)≤
      (h+1)*(∑ u∈keptGroups p h B G q marks,groupBase p G u)+
      (∑ u∈Finset.range q,marks u)+h*(2*B*B)*(G*(B+G)) := by
  let J := keptGroups p h B G q marks
  let small := fun u=>Nat.sqrt (visiblePop p (u*G)) < B
  let heavy := fun u=>B≤Nat.sqrt (visiblePop p (u*G)) ∧ visiblePop p (u*G)<16*h*h*marks u
  have hterm (u : ℕ) (hu : u∈Finset.range q) :
      h*groupWeight p G u≤(if u∈J then (h+1)*groupBase p G u else 0)+
        marks u+(if small u then h*(G*(B+G)) else 0) := by
    by_cases hkeep : u∈J
    · have hs := (Finset.mem_filter.mp hkeep).2
      have hw := (groupWeight_close p G u (hBig.trans hs.1)).1
      have h' : h*groupWeight p G u≤(h+1)*groupBase p G u := by
        calc
          _ ≤ h*(groupBase p G u+G) := Nat.mul_le_mul_left h hw
          _ = h*groupBase p G u+h*G := by ring
          _ ≤ h*groupBase p G u+groupBase p G u := Nat.add_le_add_left (by
            unfold groupBase
            rw [Nat.mul_comm h G]
            exact Nat.mul_le_mul_left G (hB.trans hs.1)) _
          _ = _ := by ring
      rw [if_pos hkeep]
      exact h'.trans (by omega)
    · rw [if_neg hkeep,zero_add]
      by_cases hsmall : small u
      · rw [if_pos hsmall]
        exact (Nat.mul_le_mul_left h (groupWeight_small p G u B hsmall)).trans (by omega)
      · rw [if_neg hsmall,add_zero]
        have hs : B≤Nat.sqrt (visiblePop p (u*G)) := le_of_not_gt hsmall
        have hheavy : visiblePop p (u*G)<16*h*h*marks u := by
          by_contra hn
          exact hkeep (Finset.mem_filter.mpr ⟨hu,hs,le_of_not_gt hn⟩)
        exact groupWeight_heavy p h B G u (marks u) (by omega) hBig hscale hs hheavy
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,← Finset.mul_sum,
    Finset.sum_const,smul_eq_mul]
  have hJ : (Finset.range q).filter (fun u=>u∈J)=J := by
    ext u
    simp only [Finset.mem_filter,and_iff_right_iff_imp]
    exact fun hu=>(Finset.mem_filter.mp hu).1
  rw [hJ]
  have hsmall := smallGroups_card p G q B hG hq
  have hh := Nat.mul_le_mul_right (h*(G*(B+G))) hsmall
  change ((Finset.range q).filter small).card*(h*(G*(B+G)))≤(2*B*B)*(h*(G*(B+G))) at hh
  change (h+1)*(∑ u∈J,groupBase p G u)+(∑ u∈Finset.range q,marks u)+
      ((Finset.range q).filter small).card*(h*(G*(B+G)))≤_
  calc
    _≤(h+1)*(∑ u∈J,groupBase p G u)+(∑ u∈Finset.range q,marks u)+(2*B*B)*(h*(G*(B+G))) := by omega
    _=_ := by rw [show (2*B*B)*(h*(G*(B+G)))=h*(2*B*B)*(G*(B+G)) by ring]


variable {K : Type*} [Field K] {n : ℕ}

theorem gradeGroups_marks_sum (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (G q : ℕ) :
    (∑ u∈Finset.range q,windowMarks D V (u*G) (u*G+G))=windowMarks D V 0 (q*G) := by
  unfold windowMarks
  rw [Finset.sum_add_distrib]
  have hh (f : ℕ→ℕ) (hf : Monotone f) :
      (∑ u∈Finset.range q,(f (u*G+G)-f (u*G)))=f (q*G)-f 0 := by
    have he := rank_window_telescope f hf 0 G q
    simpa only [zero_add,Nat.add_mul,one_mul] using he
  rw [hh (fun j=>finrank K (D j)) (fun _ _ h=>Submodule.finrank_mono (hD h)),
      hh (fun j=>finrank K (V j)) (fun _ _ h=>Submodule.finrank_mono (hV h))]

/-- There are at most G leftover grades after grouping the first p−1
steps; the last grade is accounted for in the same tail. -/
theorem groupWeight_tail (p G : ℕ) (hG : 0 < G) (hp : 0 < p) :
    visibleRootSum p≤(∑ u∈Finset.range ((p-1)/G),groupWeight p G u)+G*Nat.sqrt p := by
  let q := (p-1)/G
  have hq : q*G≤p-1 := by
    have h := Nat.mul_div_le (p-1) G
    rwa [Nat.mul_comm] at h
  have he : p=q*G+(p-q*G) := by omega
  have hr : p-q*G≤G := by
    have h := Nat.div_add_mod (p-1) G
    have hm := Nat.mod_lt (p-1) hG
    change G*q+(p-1)%G=p-1 at h
    rw [Nat.mul_comm G q] at h
    omega
  unfold visibleRootSum groupWeight
  change (∑ j∈Finset.range p,Nat.sqrt (visiblePop p j))≤_
  rw [sum_grade_groups (fun j=>Nat.sqrt (visiblePop p j)) G q]
  rw [show Finset.range p=Finset.range (q*G+(p-q*G)) by rw [← he],Finset.sum_range_add]
  have ht := Finset.sum_le_sum (s:=Finset.range (p-q*G)) (fun j _=>Nat.sqrt_le_sqrt (show visiblePop p (q*G+j)≤p from by unfold visiblePop; omega))
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at ht
  exact Nat.add_le_add_left (ht.trans (Nat.mul_le_mul_right _ hr)) _

/-- A group-level weight lower bound with an explicit finite constant
and one small endpoint term. -/
theorem actual_kept_group_area (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (p h B G : ℕ) (hh : 2≤h) (hG : 0 < G) (hp : 0 < p)
    (hB : h≤B) (hBig : G≤B) (hscale : 32*G*h*h*h≤B) :
    let q := (p-1)/G
    let marks := fun u=>windowMarks D V (u*G) (u*G+G)
    h*visibleRootSum p≤
      (h+1)*(∑ u∈keptGroups p h B G q marks,groupBase p G u)+
      2*n+h*(2*B*B)*(G*(B+G))+h*G*Nat.sqrt p := by
  let q := (p-1)/G
  let marks := fun u=>windowMarks D V (u*G) (u*G+G)
  have hq : q*G≤p := by
    have h := Nat.mul_div_le (p-1) G
    rw [Nat.mul_comm] at h
    exact h.trans (Nat.sub_le _ _)
  have hh' := kept_groups_weight_lower p h B G q marks hh hG hq hB hBig hscale
  have ht := Nat.mul_le_mul_left h (groupWeight_tail p G hG hp)
  change h*visibleRootSum p≤h*((∑ u∈Finset.range q,groupWeight p G u)+G*Nat.sqrt p) at ht
  rw [Nat.mul_add] at ht
  have hm := gradeGroups_marks_sum D V hD hV G q
  have hm' : (∑ u∈Finset.range q,marks u)≤2*n := hm.trans_le (windowMarks_le_twice_stages D V 0 (q*G))
  rw [← Nat.mul_assoc] at ht
  change h*visibleRootSum p≤(h+1)*(∑ u∈keptGroups p h B G q marks,groupBase p G u)+2*n+h*(2*B*B)*(G*(B+G))+h*G*Nat.sqrt p
  omega

theorem keptGroupBase_le_twice_area (p h B G q : ℕ) (marks : ℕ→ℕ)
    (hG : G≤B) (hB : 2≤B) (hq : q*G≤p) :
    (∑ u∈keptGroups p h B G q marks,groupBase p G u)≤2*visibleRootSum p := by
  have hterm (u : ℕ) (hu : u∈keptGroups p h B G q marks) :
      groupBase p G u≤2*groupWeight p G u := by
    have h := (Finset.mem_filter.mp hu).2
    have hclose := (groupWeight_close p G u (hG.trans h.1)).2
    have hroot : 2*G≤groupBase p G u := by
      unfold groupBase
      rw [Nat.mul_comm 2 G]
      exact Nat.mul_le_mul_left G (hB.trans h.1)
    omega
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  apply Nat.mul_le_mul_left _
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Nat.zero_le _)).trans ?_
  unfold groupWeight visibleRootSum
  change (∑ u∈Finset.range q, ∑ j∈Finset.range G,Nat.sqrt (visiblePop p (u*G+j)))≤
    ∑ j∈Finset.range p,Nat.sqrt (visiblePop p j)
  rw [sum_grade_groups (fun j=>Nat.sqrt (visiblePop p j)) G q]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq) (fun _ _ _=>Nat.zero_le _)

/-- A finite order bound absorbs any fixed group-setup constant and
linear-root endpoint cost into the visible area. -/
theorem visibleArea_absorbs (p C D : ℕ) (h : max (C+D+2) 6≤Nat.sqrt (p/2)) :
    C+D*Nat.sqrt p≤visibleRootSum p := by
  let r := Nat.sqrt (p/2)
  have hr : 6≤r := le_trans (le_max_right _ _) h
  have hCD : C+D+2≤r := le_trans (le_max_left _ _) h
  have ha := visibleRootSum_sharp_lower p
  change 4*r^3≤3*visibleRootSum p+6*r^2 at ha
  have hr2 : 6*r^2≤r^3 := by
    rw [show r^3=r*r^2 by ring]
    exact Nat.mul_le_mul_right _ hr
  have harea : r^3≤visibleRootSum p := by omega
  have hroot : Nat.sqrt p≤2*r+2 := by
    have hs := Nat.lt_succ_sqrt (p/2)
    change p/2 < (r+1)*(r+1) at hs
    apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt.mpr
    change p < (2*r+2+1)*(2*r+2+1)
    rw [show (2*r+2+1)*(2*r+2+1)=4*((r+1)*(r+1))+4*r+5 by ring]
    omega
  have h1 : C+D*Nat.sqrt p≤r+r*(2*r+2) := Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) hroot)
  refine (h1.trans ?_).trans harea
  calc
    _=2*r^2+3*r := by ring
    _≤3*r^2 := by
      have he := Nat.mul_le_mul_right r (show 3≤r by omega)
      rw [Nat.pow_two]
      omega
    _≤r^3 := by rw [show r^3=r*r^2 by ring]; exact Nat.mul_le_mul_right _ (by omega)

end
end RKResearch.Certified.Graded.Chronological
