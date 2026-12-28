module
public import RKCert.ReviewedNative.Chronological.MulticellPathBound
public import RKCert.ReviewedNative.Chronological.MixedWindowElimination

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def pairSpace (A C : Submodule K (Fin n→K)) : WindowState→Submodule K (Fin n→K)
  | .defect => A
  | .visible => C

/-- All finite paths within a given clock budget, on either initial
space, generate the two invariant window spaces. -/
def pathClosure (X B : End K (Fin n→K))
    (A C : Submodule K (Fin n→K)) (l : ℕ) (t : WindowState) : Submodule K (Fin n→K) :=
  Submodule.span K {z | ∃ (s : WindowState) (p : WindowPath s t) (w : Fin n→K),
    w∈pairSpace A C s ∧ p.cost   ≤   l ∧ z=p.action X B w}

theorem pathClosure_base (X B : End K (Fin n→K)) (A C : Submodule K (Fin n→K))
    (l : ℕ) (s : WindowState) :
    pairSpace A C s   ≤   pathClosure X B A C l s := by
  intro w hw
  apply Submodule.subset_span
  exact ⟨s,.nil s,w,hw,Nat.zero_le _,rfl⟩

theorem pathClosure_mono (X B : End K (Fin n→K)) (A C : Submodule K (Fin n→K))
    (s : WindowState) : Monotone (fun l=>pathClosure X B A C l s) := by
  intro i j hij
  apply Submodule.span_mono
  rintro _ ⟨s,p,w,hw,hp,rfl⟩
  exact ⟨s,p,w,hw,hp.trans hij,rfl⟩

theorem pathClosure_arrow (X B : End K (Fin n→K)) (A C : Submodule K (Fin n→K))
    (l : ℕ) {s t : WindowState} (a : WindowArrow s t) :
    ∀ z∈pathClosure X B A C l s,a.action X B z∈pathClosure X B A C (l+a.cost) t := by
  intro z hz
  apply (show pathClosure X B A C l s   ≤
    (pathClosure X B A C (l+a.cost) t).comap (a.action X B) from ?_) hz
  apply Submodule.span_le.mpr
  rintro _ ⟨u,p,w,hw,hp,rfl⟩
  apply Submodule.subset_span
  let q := p.append (.cons a (.nil t))
  refine ⟨u,q,w,hw,?_,?_⟩
  · rw [WindowPath.append_cost,WindowPath.cost,WindowPath.cost,add_zero]
    exact Nat.add_le_add_right hp _
  · rw [show q=p.append (.cons a (.nil t)) from rfl,WindowPath.append_action,WindowPath.action,WindowPath.action]
    rfl

theorem pathClosure_invariants (X B : End K (Fin n→K)) (A C : Submodule K (Fin n→K)) (l : ℕ) :
    let A₁ := pathClosure X B A C l .defect
    let C₁ := pathClosure X B A C l .visible
    A₁   ≤   C₁ ∧
    (∀ z∈A₁,B z∈A₁) ∧ (∀ z∈C₁,B z∈C₁) ∧
    (∀ z∈A₁,X z∈C₁) ∧ (∀ z∈C₁,commutatorResidual X B z∈A₁) := by
  intro A₁ C₁
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z hz
    have h := pathClosure_arrow X B A C l WindowArrow.enter z hz
    simpa [WindowArrow.cost,WindowArrow.action] using h
  · intro z hz
    have h := pathClosure_arrow X B A C l (.primitive .defect) z hz
    simpa [WindowArrow.cost,WindowArrow.action] using h
  · intro z hz
    have h := pathClosure_arrow X B A C l (.primitive .visible) z hz
    simpa [WindowArrow.cost,WindowArrow.action] using h
  · intro z hz
    have h := pathClosure_arrow X B A C l WindowArrow.enterClock z hz
    simpa [WindowArrow.cost,WindowArrow.action] using h
  · intro z hz
    have h := pathClosure_arrow X B A C l WindowArrow.residual z hz
    simpa [WindowArrow.cost,WindowArrow.action] using h

theorem pathClosure_clock (X B : End K (Fin n→K)) (A C : Submodule K (Fin n→K))
    (l : ℕ) (s : WindowState) :
    (pathClosure X B A C l s).map X   ≤   pathClosure X B A C (l+1) s := by
  rintro _ ⟨z,hz,rfl⟩
  exact pathClosure_arrow X B A C l (.clock s) z hz

theorem pathClosure_contained (X B : End K (Fin n→K))
    (A C D V : Submodule K (Fin n→K)) (l : ℕ)
    (h : ∀ {s t : WindowState} (p : WindowPath s t),p.cost   ≤   l →
      ∀ z∈pairSpace A C s,
        p.action X B z∈pairSpace D V t)
    (t : WindowState) :
    pathClosure X B A C l t   ≤   pairSpace D V t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,p,w,hw,hp,rfl⟩
  exact h p hp w hw

/-- Boundary dimension charges telescope along a nested sequence
whose clock image lies in its next level. -/
theorem clockEscape_sum_bound (X : End K (Fin n→K)) (W : ℕ→Submodule K (Fin n→K))
    (hW : Monotone W) (hX : ∀ l,(W l).map X   ≤   W (l+1)) (L : ℕ) :
    (∑ l ∈ Finset.range L,clockEscapeDimension X (W l))+finrank K (W 0)   ≤   finrank K (W L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have he : finrank K (W L⊔(W L).map X : Submodule K (Fin n→K))   ≤   finrank K (W (L+1)) :=
      Submodule.finrank_mono (sup_le (hW (by omega)) (hX L))
    have hle : finrank K (W L)   ≤   finrank K (W L⊔(W L).map X : Submodule K (Fin n→K)) :=
      Submodule.finrank_mono le_sup_left
    have hδ : clockEscapeDimension X (W L)=finrank K (W L⊔(W L).map X : Submodule K (Fin n→K))-finrank K (W L) := rfl
    rw [hδ]
    omega

/-- The paid boundary sum of the two closure families cannot
exceed their total dimension growth. -/
theorem pathClosure_escape_budget (X B : End K (Fin n→K))
    (A C D V : Submodule K (Fin n→K)) (L : ℕ)
    (hD : pathClosure X B A C L .defect   ≤   D) (hV : pathClosure X B A C L .visible   ≤   V) :
    (∑ l∈Finset.range L, (clockEscapeDimension X (pathClosure X B A C l .defect)+
      clockEscapeDimension X (pathClosure X B A C l .visible)))+
      finrank K A+finrank K C   ≤   finrank K D+finrank K V := by
  have hA := clockEscape_sum_bound X (fun l=>pathClosure X B A C l .defect)
    (pathClosure_mono X B A C .defect) (fun l=>pathClosure_clock X B A C l .defect) L
  have hC := clockEscape_sum_bound X (fun l=>pathClosure X B A C l .visible)
    (pathClosure_mono X B A C .visible) (fun l=>pathClosure_clock X B A C l .visible) L
  have ha := Submodule.finrank_mono (pathClosure_base X B A C 0 .defect)
  have hc := Submodule.finrank_mono (pathClosure_base X B A C 0 .visible)
  change finrank K A   ≤   finrank K (pathClosure X B A C 0 .defect) at ha
  change finrank K C   ≤   finrank K (pathClosure X B A C 0 .visible) at hc
  have hd := Submodule.finrank_mono hD
  have hv := Submodule.finrank_mono hV
  rw [Finset.sum_add_distrib]
  omega


/-- If every zero mark in a sequence forces two adjacent marks
of the other kind, the two sequences contain at least two marks
per interior step, losing only the end effects. -/
theorem no_stop_middle_marks (d v : ℕ→ℕ) (t : ℕ)
    (hV : ∀ i,i+1 < t→v i=0→4  ≤  d i+d (i+1))
    (hD : ∀ i,i+1 < t→d (i+1)=0→4  ≤  v i+v (i+1)) :
    2*(t-1)  ≤  ∑ i∈Finset.range t,(d i+v i) := by
  cases t with
  | zero => simp
  | succ t =>
    let sd := fun i=>d i-1
    let sv := fun i=>v i-1
    let ed := fun i=>if d i=0 then 1 else 0
    let ev := fun i=>if v i=0 then 1 else 0
    have h1 : ∑ i∈Finset.range t,2*ev i  ≤  ∑ i∈Finset.range t,(sd i+sd (i+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      by_cases h : v i=0
      · have := hV i (by omega) h
        dsimp [ev,sd]
        rw [if_pos h]
        omega
      · simp [ev,h]
    have h2 : ∑ i∈Finset.range t,2*ed (i+1)  ≤  ∑ i∈Finset.range t,(sv i+sv (i+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      by_cases h : d (i+1)=0
      · have := hD i (by omega) h
        dsimp [ed,sv]
        rw [if_pos h]
        omega
      · simp [ed,h]
    rw [← Finset.mul_sum,Finset.sum_add_distrib] at h1 h2
    have hsv := Finset.sum_range_succ sv t
    have hsv' := Finset.sum_range_succ' sv t
    have hsd := Finset.sum_range_succ sd t
    have hsd' := Finset.sum_range_succ' sd t
    have hev := Finset.sum_range_succ ev t
    have hed := Finset.sum_range_succ' ed t
    have hevt : ev t  ≤  1 := by dsimp [ev]; split <;> omega
    have hed0 : ed 0  ≤  1 := by dsimp [ed]; split <;> omega
    have hdrel : ∑ i∈Finset.range (t+1),(d i+ed i)=∑ i∈Finset.range (t+1),(1+sd i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [ed,sd]
      split <;> omega
    have hvrel : ∑ i∈Finset.range (t+1),(v i+ev i)=∑ i∈Finset.range (t+1),(1+sv i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [ev,sv]
      split <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at hdrel hvrel
    rw [Finset.sum_add_distrib]
    omega

/-- A finite collection of candidate closure pairs contains one
with fee at most the average, expressed without division. -/
theorem exists_small_fee (f : ℕ→ℕ) (L q : ℕ) (hL : 0 < L)
    (hq : ∑ l∈Finset.range L,f l  ≤  q) :
    ∃ l < L,f l*L  ≤  q := by
  have hne : (Finset.range L).Nonempty := ⟨0,Finset.mem_range.mpr hL⟩
  obtain ⟨l,hl,hmin⟩ := Finset.exists_min_image (Finset.range L) f hne
  refine ⟨l,Finset.mem_range.mp hl,?_⟩
  have h := Finset.sum_le_sum (fun i hi=>hmin i hi)
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_comm] at h
  exact h.trans hq


def windowMarks (D V : ℕ→Submodule K (Fin n→K)) (a b : ℕ) : ℕ :=
  (finrank K (D b)-finrank K (D a))+(finrank K (V b)-finrank K (V a))

theorem windowMarks_add (D V : ℕ→Submodule K (Fin n→K))
    (hD : Monotone D) (hV : Monotone V) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    windowMarks D V a b+windowMarks D V b c=windowMarks D V a c := by
  have hda := Submodule.finrank_mono (hD hab)
  have hdb := Submodule.finrank_mono (hD hbc)
  have hva := Submodule.finrank_mono (hV hab)
  have hvb := Submodule.finrank_mono (hV hbc)
  dsimp [windowMarks]
  omega

theorem windowMarks_sum (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (a t : ℕ) :
    (∑ u∈Finset.range t,((finrank K (D (a+u+1))-finrank K (D (a+u)))+
      (finrank K (V (a+u+1))-finrank K (V (a+u)))))=windowMarks D V a (a+t) := by
  induction t with
  | zero => simp [windowMarks]
  | succ t ih =>
    rw [Finset.sum_range_succ,ih]
    exact windowMarks_add D V hD hV a (a+t) (a+t+1) (by omega) (by omega)

def WindowPair (X B : End K (Fin n→K)) (A C : Submodule K (Fin n→K)) : Prop :=
  A ≤ C ∧ (∀ z∈A,B z∈A) ∧ (∀ z∈C,B z∈C) ∧ (∀ z∈A,X z∈C) ∧
    (∀ z∈C,commutatorResidual X B z∈A)

theorem pathClosure_pair (X B : End K (Fin n→K)) (A C : Submodule K (Fin n→K)) (l : ℕ) :
    WindowPair X B (pathClosure X B A C l .defect) (pathClosure X B A C l .visible) :=
  pathClosure_invariants X B A C l

def closureFee (X B : End K (Fin n→K)) (A C : Submodule K (Fin n→K)) (l : ℕ) : ℕ :=
  clockEscapeDimension X (pathClosure X B A C l .defect)+
    clockEscapeDimension X (pathClosure X B A C l .visible)

theorem closureFee_sum (X B : End K (Fin n→K)) (D V : ℕ→Submodule K (Fin n→K))
    (a b L : ℕ) (hab : a ≤ b) (hD : Monotone D) (hV : Monotone V)
    (h : ∀ {s t : WindowState} (p : WindowPath s t),p.cost ≤ L→
      ∀ z∈stateFlag D V s a,p.action X B z∈stateFlag D V t b) :
    (∑ l∈Finset.range L,closureFee X B (D a) (V a) l) ≤ windowMarks D V a b := by
  have hg : ∀ t,pathClosure X B (D a) (V a) L t ≤ stateFlag D V t b := by
    intro t
    have he := pathClosure_contained X B (D a) (V a) (D b) (V b) L
      (by intro s t p hp z hz; cases s <;> cases t <;> exact h p hp z hz) t
    cases t <;> exact he
  have he := pathClosure_escape_budget X B (D a) (V a) (D b) (V b) L (hg .defect) (hg .visible)
  have hda := Submodule.finrank_mono (hD hab)
  have hva := Submodule.finrank_mono (hV hab)
  change (∑ l∈Finset.range L,closureFee X B (D a) (V a) l)+
    finrank K (D a)+finrank K (V a) ≤ finrank K (D b)+finrank K (V b) at he
  dsimp [windowMarks]
  omega

/-- Complete weak window fee theorem, J=3 with the conservative
13-grade reserve. The two outside segments use path closures;
the middle segment has no stops and pays two marks per interior step. -/
theorem window_fee_bound
    (D V : ℕ→Submodule K (Fin n→K)) (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (htri : B.IsLowerTriangular) (hD : Monotone D) (hV : Monotone V)
    (hDV : ∀ i,D i ≤ V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→(diagonal x).mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→(diagonal x).mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (a+2))
    (T : ℕ) :
    ∃ φ : ℕ,φ ≤ 2 ∧ (T-27)*φ ≤ windowMarks D V 0 T ∧
      (φ=2 ∨ ∃ A C : Submodule K (Fin n→K),
        D 0 ≤ A ∧ A ≤ D T ∧ V 0 ≤ C ∧ C ≤ V T ∧
        WindowPair (diagonal x).mulVecLin B.mulVecLin A C ∧
        clockEscapeDimension (diagonal x).mulVecLin A+
          clockEscapeDimension (diagonal x).mulVecLin C=φ) := by
  let X := (diagonal x).mulVecLin
  let S := (Finset.range T).filter (fun r=>VStop D V r 3)
  let r₁ := if h : S.Nonempty then S.min' h else T
  have hr₁ : r₁ ≤ T := by
    dsimp [r₁]
    split
    · rename_i h
      exact (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S h)).1).le
    · exact le_rfl
  have hV₁ (h : r₁ < T) : VStop D V r₁ 3 := by
    by_cases hn : S.Nonempty
    · rw [show r₁=S.min' hn from dif_pos hn]
      exact (Finset.mem_filter.mp (Finset.min'_mem S hn)).2
    · have he : r₁=T := dif_neg hn
      omega
  have hnV (r : ℕ) (hr : r < r₁) : ¬VStop D V r 3 := by
    intro h
    have hm : r∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hr.trans_le hr₁),h⟩
    have hn : S.Nonempty := ⟨r,hm⟩
    have hmin : r₁ ≤ r := by dsimp [r₁]; rw [dif_pos hn]; exact Finset.min'_le _ _ hm
    omega
  let P := (Finset.range r₁).filter (fun r=>1 ≤ r ∧ DStop D V r 3)
  let h₂ := if h : P.Nonempty then P.max' h+1 else 0
  have hh₂ : h₂ ≤ r₁ := by
    dsimp [h₂]
    split
    · rename_i h
      have he := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem P h)).1
      omega
    · omega
  have hD₂ (h : 0 < h₂) : 1 ≤ h₂-1 ∧ DStop D V (h₂-1) 3 := by
    by_cases hn : P.Nonempty
    · rw [show h₂=P.max' hn+1 from dif_pos hn]
      simpa using (Finset.mem_filter.mp (Finset.max'_mem P hn)).2
    · have he : h₂=0 := dif_neg hn
      omega
  have hnD (r : ℕ) (hr : h₂ ≤ r) (hr' : r < r₁) (hr1 : 1 ≤ r) : ¬DStop D V r 3 := by
    intro h
    have hm : r∈P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr',hr1,h⟩
    have hn : P.Nonempty := ⟨r,hm⟩
    have hmax : r+1 ≤ h₂ := by dsimp [h₂]; rw [dif_pos hn]; exact Nat.add_le_add_right (Finset.le_max' _ _ hm) _
    omega
  let h₁ := T-r₁
  let t := r₁-h₂
  let L₁ := h₁-13
  let L₂ := h₂-13
  let F₁ := closureFee X B.mulVecLin (D r₁) (V r₁)
  let F₂ := closureFee X B.mulVecLin (D 0) (V 0)
  have H₁ (h : 0 < L₁) {s u : WindowState} (p : WindowPath s u) (hp : p.cost ≤ L₁)
      (z : Fin n→K) (hz : z∈stateFlag D V s r₁) : p.action X B.mulVecLin z∈stateFlag D V u T := by
    have hlt : r₁ < T := by dsimp [L₁,h₁] at h; omega
    obtain ⟨hs,hb⟩ := hV₁ hlt
    have hz' : z∈match s with | .defect=>D r₁ | .visible=>V r₁ := by cases s <;> exact hz
    have he := vstop_path_bound D V x B htri hD hV hDV hBD hXD hBV hXV hQ
      r₁ 3 r₁ hs le_rfl hb p z hz'
    have he' : p.action X B.mulVecLin z∈stateFlag D V u (r₁+(3*3+2)+1+p.cost) := by
      cases u <;> exact he
    exact stateFlag_mono D V hD hV u (by dsimp [L₁,h₁] at hp h; omega) he'
  have H₂ (h : 0 < L₂) {s u : WindowState} (p : WindowPath s u) (hp : p.cost ≤ L₂)
      (z : Fin n→K) (hz : z∈stateFlag D V s 0) : p.action X B.mulVecLin z∈stateFlag D V u h₂ := by
    obtain ⟨hr,hs,hb⟩ := hD₂ (by dsimp [L₂] at h; omega)
    have hz' : z∈match s with | .defect=>D 0 | .visible=>V 0 := by cases s <;> exact hz
    have he := dstop_path_bound D V x B htri hD hV hDV hBD hXD hBV hXV hQ
      (h₂-1) 3 0 hr hs hb p (by dsimp [L₂] at *; omega) z hz'
    have he' : p.action X B.mulVecLin z∈stateFlag D V u (h₂-1+1) := by cases u <;> exact he
    exact stateFlag_mono D V hD hV u (by omega) he'
  have hsum₁ : ∑ l∈Finset.range L₁,F₁ l ≤ windowMarks D V r₁ T := by
    by_cases h : 0 < L₁
    · exact closureFee_sum X B.mulVecLin D V r₁ T L₁ hr₁ hD hV (H₁ h)
    · have he : L₁=0 := by omega
      rw [he,Finset.range_zero,Finset.sum_empty]
      exact Nat.zero_le _
  have hsum₂ : ∑ l∈Finset.range L₂,F₂ l ≤ windowMarks D V 0 h₂ := by
    by_cases h : 0 < L₂
    · exact closureFee_sum X B.mulVecLin D V 0 h₂ L₂ (Nat.zero_le _) hD hV (H₂ h)
    · have he : L₂=0 := by omega
      rw [he,Finset.range_zero,Finset.sum_empty]
      exact Nat.zero_le _
  let dm := fun u=>finrank K (D (h₂+u+1))-finrank K (D (h₂+u))
  let vm := fun u=>finrank K (V (h₂+u+1))-finrank K (V (h₂+u))
  have hmidV (u : ℕ) (hu : u+1 < t) (hz : vm u=0) : 4 ≤ dm u+dm (u+1) := by
    let r := h₂+u
    have hr : r < r₁ := by dsimp [t,r] at *; omega
    have hvl : V r ≤ V (r+1) := hV (by omega)
    have hvdim := Submodule.finrank_mono hvl
    have heq : finrank K (V r)=finrank K (V (r+1)) := by dsimp [vm,r] at *; omega
    have hflat := Submodule.eq_of_le_of_finrank_eq hvl heq
    have hn := hnV r hr
    have hbad : ¬finrank K (D (r+2)) ≤ finrank K (D r)+3 := fun hp=>hn ⟨hflat,hp⟩
    have hd1 := Submodule.finrank_mono (hD (show r ≤ r+1 by omega))
    have hd2 := Submodule.finrank_mono (hD (show r+1 ≤ r+2 by omega))
    have hdmu : dm u=finrank K (D (r+1))-finrank K (D r) := rfl
    have hdmu' : dm (u+1)=finrank K (D (r+2))-finrank K (D (r+1)) := by
      dsimp [dm]
      rw [show h₂+(u+1)=r+1 from by dsimp [r]; omega,
        show r+1+1=r+2 from by omega]
    rw [hdmu,hdmu']
    omega
  have hmidD (u : ℕ) (hu : u+1 < t) (hz : dm (u+1)=0) : 4 ≤ vm u+vm (u+1) := by
    let r := h₂+u+1
    have hr : r < r₁ := by dsimp [t,r] at *; omega
    have hdl : D r ≤ D (r+1) := hD (by omega)
    have hddim := Submodule.finrank_mono hdl
    have hdmu : dm (u+1)=finrank K (D (r+1))-finrank K (D r) := by
      dsimp [dm]
      rw [show h₂+(u+1)=r from by dsimp [r]; omega]
    have heq : finrank K (D r)=finrank K (D (r+1)) := by rw [hdmu] at hz; omega
    have hflat := Submodule.eq_of_le_of_finrank_eq hdl heq
    have hn := hnD r (by dsimp [r]; omega) hr (by dsimp [r]; omega)
    have hbad : ¬finrank K (V (r+1)) ≤ finrank K (V (r-1))+3 := fun hp=>hn ⟨hflat,hp⟩
    have hv1 := Submodule.finrank_mono (hV (show r-1 ≤ r by omega))
    have hv2 := Submodule.finrank_mono (hV (show r ≤ r+1 by omega))
    have he : r-1=h₂+u := by simp [r]
    have hvmu : vm u=finrank K (V r)-finrank K (V (r-1)) := by
      dsimp [vm]
      rw [he]
    have hvmu' : vm (u+1)=finrank K (V (r+1))-finrank K (V r) := by
      dsimp [vm]
      rw [show h₂+(u+1)=r from by dsimp [r]; omega]
    rw [hvmu,hvmu']
    omega
  have hmid := no_stop_middle_marks dm vm t hmidV hmidD
  change 2*(t-1) ≤ _ at hmid
  rw [show (∑ i∈Finset.range t,(dm i+vm i))=windowMarks D V h₂ (h₂+t) from
    windowMarks_sum D V hD hV h₂ t] at hmid
  have hsum : h₂+t=r₁ := by dsimp [t]; omega
  rw [hsum] at hmid
  let Candidate := fun φ : ℕ=>φ=2 ∨ (∃ l < L₁,F₁ l=φ) ∨ (∃ l < L₂,F₂ l=φ)
  have hex : ∃ φ,Candidate φ := ⟨2,Or.inl rfl⟩
  let φ := Nat.find hex
  have hφ := Nat.find_spec hex
  have hφ2 : φ ≤ 2 := Nat.find_min' hex (Or.inl rfl)
  have hp₁ : L₁*φ ≤ windowMarks D V r₁ T := by
    have h : (∑ l∈Finset.range L₁,φ) ≤ ∑ l∈Finset.range L₁,F₁ l :=
      Finset.sum_le_sum (fun l hl=>Nat.find_min' hex (Or.inr (Or.inl ⟨l,Finset.mem_range.mp hl,rfl⟩)))
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h
    exact h.trans hsum₁
  have hp₂ : L₂*φ ≤ windowMarks D V 0 h₂ := by
    have h : (∑ l∈Finset.range L₂,φ) ≤ ∑ l∈Finset.range L₂,F₂ l :=
      Finset.sum_le_sum (fun l hl=>Nat.find_min' hex (Or.inr (Or.inr ⟨l,Finset.mem_range.mp hl,rfl⟩)))
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h
    exact h.trans hsum₂
  have hpm : (t-1)*φ ≤ windowMarks D V h₂ r₁ := by
    exact (Nat.mul_le_mul_left _ hφ2).trans (by rwa [Nat.mul_comm])
  have htotal := windowMarks_add D V hD hV 0 h₂ r₁ (Nat.zero_le _) hh₂
  have htotal' := windowMarks_add D V hD hV 0 r₁ T (Nat.zero_le _) hr₁
  have hl : T-27 ≤ L₁+L₂+(t-1) := by dsimp [L₁,L₂,h₁,t]; omega
  have hpay : (T-27)*φ ≤ windowMarks D V 0 T := by
    apply (Nat.mul_le_mul_right φ hl).trans
    rw [Nat.add_mul,Nat.add_mul]
    omega
  refine ⟨φ,hφ2,hpay,?_⟩
  rcases hφ with h|⟨l,hl,hf⟩|⟨l,hl,hf⟩
  · exact Or.inl h
  · right
    let A := pathClosure X B.mulVecLin (D r₁) (V r₁) l .defect
    let C := pathClosure X B.mulVecLin (D r₁) (V r₁) l .visible
    have ht (u : WindowState) : pathClosure X B.mulVecLin (D r₁) (V r₁) l u ≤ stateFlag D V u T := by
      have he := pathClosure_contained X B.mulVecLin (D r₁) (V r₁) (D T) (V T) l
        (by intro s t p hp z hz; cases s <;> cases t <;> exact H₁ (by omega) p (by omega) z hz) u
      cases u <;> exact he
    refine ⟨A,C,(hD (Nat.zero_le _)).trans (pathClosure_base X B.mulVecLin (D r₁) (V r₁) l .defect),
      ht .defect,(hV (Nat.zero_le _)).trans (pathClosure_base X B.mulVecLin (D r₁) (V r₁) l .visible),
      ht .visible,pathClosure_pair X B.mulVecLin _ _ _,hf⟩
  · right
    let A := pathClosure X B.mulVecLin (D 0) (V 0) l .defect
    let C := pathClosure X B.mulVecLin (D 0) (V 0) l .visible
    have ht (u : WindowState) : pathClosure X B.mulVecLin (D 0) (V 0) l u ≤ stateFlag D V u h₂ := by
      have he := pathClosure_contained X B.mulVecLin (D 0) (V 0) (D h₂) (V h₂) l
        (by intro s t p hp z hz; cases s <;> cases t <;> exact H₂ (by omega) p (by omega) z hz) u
      cases u <;> exact he
    refine ⟨A,C,pathClosure_base X B.mulVecLin (D 0) (V 0) l .defect,
      (ht .defect).trans (hD (hh₂.trans hr₁)),pathClosure_base X B.mulVecLin (D 0) (V 0) l .visible,
      (ht .visible).trans (hV (hh₂.trans hr₁)),pathClosure_pair X B.mulVecLin _ _ _,hf⟩

end
end RKResearch.Certified.Graded.Chronological
