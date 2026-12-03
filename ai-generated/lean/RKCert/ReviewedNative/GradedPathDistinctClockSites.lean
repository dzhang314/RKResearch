module

public import RKCert.ReviewedNative.GradedPathHeightSingletonCensus

@[expose] public section

/-! A dimension-one height fibre admits one mark.  Conversely, absence
of a fifth mark forces two physical rows of unequal numerical clocks
in each of the other two interior fibres.  No tableau order is assumed. -/
namespace RKResearch.Certified.GradedPathHeight.Profile
variable {I R K : Type*} [Zero R] [Zero K] {N : Matrix I I R} {b : I→R}

def UniformClock (D : Profile N b 7) (c : I→K) (r : ℕ) : Prop :=
  ∃ z,∀ i,D.active i → D.level i=r → c i=z

def SplitClock (D : Profile N b 7) (c : I→K) (r : ℕ) : Prop :=
  ∃ i j,D.active i ∧ D.level i=r ∧ D.active j ∧ D.level j=r ∧ c i≠c j

omit [Zero K] in
theorem uniform_of_alone (D : Profile N b 7) (c : I→K) {r : ℕ} {i : I} (h : D.Alone r i) :
    D.UniformClock c r := ⟨c i,fun j a v =>congrArg c (h.2.2 j a v)⟩

omit [Zero K] in
theorem split_of_not_uniform (D : Profile N b 7) (c : I→K) {r : ℕ}
    (non : ¬D.UniformClock c r) (someRow : ∃ i,D.active i ∧ D.level i=r) :
    D.SplitClock c r := by
  obtain ⟨i,ai,li⟩:=someRow
  by_contra missing
  exact non ⟨c i,fun j aj lj=>Classical.byContradiction (fun ne=>missing ⟨j,i,aj,lj,ai,li,ne⟩)⟩

private theorem complement_table : ∀ a k l d : Fin 6,a<k → k<l → l<d →
    ∃ m e : Fin 6,m<e ∧ ∀ r : Fin 6,r≠m → r≠e → r=a ∨ r=k ∨ r=l ∨ r=d := by decide

variable [Fintype I]

private theorem four_other (D : Profile N b 7) (width : Fintype.card I≤10)
    (occ : ∀ r,r≤7 → ∃ i,D.active i ∧ D.level i=r) :
    ∃ m e : Fin 6,m<e ∧ ∀ r,0<r → r<7 → r≠m.val+1 → r≠e.val+1 → ∃ i,D.Alone r i := by
  obtain ⟨a,k,l,d,ia,ik,il,id,pa,ak,kl,ld,dt,ha,hk,hl,hd⟩:=D.four_of_eight_levels width occ
  let coord (n : ℕ) (up : n<7) : Fin 6:=⟨n-1,by omega⟩
  have readback (n : ℕ) (pos : 0<n) (up : n<7) : (coord n up).val+1=n := by dsimp [coord]; omega
  obtain ⟨m,e,me,f⟩:=complement_table (coord a (by omega)) (coord k (by omega))
    (coord l (by omega)) (coord d dt) (by change a-1<k-1; omega)
    (by change k-1<l-1; omega) (by change l-1<d-1; omega)
  refine ⟨m,e,me,?_⟩
  intro r pos up rm re
  have get {n : ℕ} (pn : 0<n) (un : n<7) (z : coord r up=coord n un) : r=n :=
    (readback r pos up).symm.trans ((congrArg (fun j : Fin 6=>j.val+1) z).trans (readback n pn un))
  have m0 : coord r up≠m := fun eq=>rm ((readback r pos up).symm.trans (congrArg (fun j : Fin 6=>j.val+1) eq))
  have e0 : coord r up≠e := fun eq=>re ((readback r pos up).symm.trans (congrArg (fun j : Fin 6=>j.val+1) eq))
  rcases f _ m0 e0 with aa|kk|ll|dd
  · rw [get pa (by omega) aa]; exact ⟨ia,ha⟩
  · rw [get (by omega) (by omega) kk]; exact ⟨ik,hk⟩
  · rw [get (by omega) (by omega) ll]; exact ⟨il,hl⟩
  · rw [get (by omega) dt dd]; exact ⟨id,hd⟩

/-- A marked-singleton exclusion for all ordered pairs yields two
genuinely different-clock fibres. This does not use numerical clock
order or assert anything about the signs of individual weights. -/
theorem split_sites_of_no_fifth (D : Profile N b 7) (c : I→K) (width : Fintype.card I≤10)
    (occ : ∀ r,r≤7 → ∃ i,D.active i ∧ D.level i=r)
    (veto : ∀ m e : Fin 6,m≠e → ∀ clock : ℕ→K,
      (∀ r,0<r → r<7 → r≠m.val+1 → ∀ i,D.active i → D.level i=r → c i=clock r) →
      (∀ r,0<r → r<7 → r≠m.val+1 → r≠e.val+1 → ∃ i,D.Alone r i) → False) :
    ∃ m e : Fin 6,m<e ∧ D.SplitClock c (m.val+1) ∧ D.SplitClock c (e.val+1) ∧
      ∀ r,0<r → r<7 → r≠m.val+1 → r≠e.val+1 → ∃ i,D.Alone r i := by
  classical
  obtain ⟨m,e,lt,other⟩:=four_other D width occ
  have one (p t : Fin 6) (ne : p≠t)
      (rest : ∀ r,0<r → r<7 → r≠p.val+1 → r≠t.val+1 → ∃ i,D.Alone r i) :
      D.SplitClock c (t.val+1) := by
    apply D.split_of_not_uniform c _ (occ _ (by omega))
    intro unif
    let clock (r : ℕ) : K := if u:D.UniformClock c r then u.choose else 0
    apply veto p t ne clock _ rest
    intro r pos up np i ai li
    have good : D.UniformClock c r := by
      by_cases matchSite : r=t.val+1
      · simpa only [matchSite] using unif
      · obtain ⟨j,hj⟩:=rest r pos up np matchSite
        exact D.uniform_of_alone c hj
    simpa only [clock,dite_eq_left good] using good.choose_spec i ai li
  exact ⟨m,e,lt,one e m lt.ne' (fun r pr ur er mr=>other r pr ur mr er),one m e lt.ne other,other⟩

end RKResearch.Certified.GradedPathHeight.Profile
