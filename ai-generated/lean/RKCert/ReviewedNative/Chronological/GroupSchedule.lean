module
public import RKCert.ReviewedNative.Chronological.GroupScale

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K F : Type*} [Field K] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : ℕ}

/-- Actual active physical sites expressed in offset coordinates. -/
def sliceActive (S : Finset (Fin n)) (a e : ℕ) (he : e≤n) : Finset (Fin (e-a)) :=
  Finset.univ.filter (fun i=>(sliceIndex a e he i).val∈S)

theorem sliceActive_interval_card (S : Finset (Fin n)) (a e : ℕ) (he : e≤n)
    (c d : ℕ) (hd : d≤e-a) (hc : c≤d) :
    ((sliceActive S a e he).filter (fun i=>c≤ i.val ∧ i.val < d)).card=
      (S.filter (fun i=>a+c≤ i.val ∧ i.val < a+d)).card := by
  let E := sliceIndex a e he
  let f : Fin (e-a)→Fin n := fun i=>(E i).val
  let U := (sliceActive S a e he).filter (fun i=>c≤ i.val ∧ i.val < d)
  have hin : Function.Injective f := fun _ _ h=>E.injective (Subtype.ext h)
  have heq : U.image f=S.filter (fun i=>a+c≤ i.val ∧ i.val < a+d) := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      simp only [U,sliceActive,Finset.mem_filter,Finset.mem_univ,true_and] at hj
      apply Finset.mem_filter.mpr
      refine ⟨hj.1,?_⟩
      change a+c≤a+j.val ∧ a+j.val < a+d
      omega
    · intro hi
      have hi' := Finset.mem_filter.mp hi
      have hmem : a≤ i.val ∧ i.val < e := by
        have h := hi'.2.2
        have h' := hi'.2.1
        omega
      let j := E.symm ⟨i,hmem⟩
      have hj : f j=i := congrArg Subtype.val (E.apply_symm_apply ⟨i,hmem⟩)
      have hj' : a+j.val=i.val := congrArg Fin.val hj
      apply Finset.mem_image.mpr
      refine ⟨j,?_,hj⟩
      simp only [U,sliceActive,Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨?_,by omega,by omega⟩
      change f j∈S
      rw [hj]
      exact hi'.1
  rw [← heq,Finset.card_image_of_injective U hin]

theorem sliceActive_card (S : Finset (Fin n)) (a e : ℕ) (he : e≤n) (hae : a≤e) :
    (sliceActive S a e he).card=(S.filter (fun i=>a≤ i.val ∧ i.val < e)).card := by
  have hh := sliceActive_interval_card S a e he 0 (e-a) le_rfl (Nat.zero_le _)
  rw [show a+(e-a)=e by omega,add_zero] at hh
  rw [show (sliceActive S a e he).filter (fun i=>0≤ i.val ∧ i.val < e-a)=sliceActive S a e he from
    Finset.filter_true_of_mem (fun i _=>⟨Nat.zero_le _,i.isLt⟩)] at hh
  exact hh

/-- The fixed block schedule data are shared by every grade in the
group and by all three sums. -/
structure ScheduledBlock (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (D V : ℕ→Submodule K (Fin n→K)) (a e g G T q M : ℕ) where
  cells : ℕ
  cuts : PhysicalCuts (e-a) cells
  fee : ℕ→ℕ→ℕ
  capFee : ∀ u < q,∀ k < cells,fee u k≤2
  capActive : ∀ k < cells,((activePositions (D g) (V g)).filter
    (fun i=>a+cuts.cut k≤ i.val ∧ i.val < a+cuts.cut (k+1))).card≤M
  paid : (T-27)*(∑ u∈Finset.range q,∑ k∈Finset.range cells,fee u k)≤sectionMarkCount D V a e g (g+G)
  blockFee : ∀ u < q,∀ j,g≤ j→j < g+G→
    let good := fun k=>fee u k≤1
    (∑ i∈runStarts cells good,(runNumerator D V (a+cuts.cut i) (a+cuts.cut (runEnd cells good i)) g j (g+G):F)/
      (runDenominator D V (a+cuts.cut i) (a+cuts.cut (runEnd cells good i)) g j (g+G):F))
      ≤2+∑ k∈Finset.range cells,(fee u k:F)

/-- Construct cell cuts inside a real physical block, and use the
actual paid proof to select its fees. -/
theorem scheduledBlock_exists {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (a e g hscale s : ℕ) (he : e≤n) (hae : a≤e) (hh : 2≤hscale) (hs : 2*hscale≤s)
    (hp : g+scaleGroup hscale<p) (hc : scaleCells hscale+1≤p)
    (hcap : ((activePositions (paidWordDefect A b p g) (acWordSpace A g)).filter
      (fun i=>a≤ i.val ∧ i.val < e)).card≤hscale*s) :
    ∃ C : ScheduledBlock F (paidWordDefect A b p) (acWordSpace A) a e g
        (scaleGroup hscale) (scaleT hscale) (scaleWindows hscale) (s/hscale),
      C.cells≤scaleCells hscale := by
  let S := activePositions (paidWordDefect A b p g) (acWordSpace A g)
  let U := sliceActive S a e he
  let M := s/hscale
  have hM : 0 < M := Nat.div_pos (by omega) (by omega)
  let C := activeCuts U M hM
  let c := U.card/M+1
  have huc : U.card≤hscale*s := by rw [sliceActive_card S a e he hae]; exact hcap
  have hcc : c≤scaleCells hscale := scale_cell_count s hscale U.card (by omega) hs huc
  obtain ⟨fee,hcapFee,hpaid,hblock⟩ := paidWord_block_schedule (F:=F) h hA a (by omega : a+(e-a)≤n) C
    g (scaleT hscale) (scaleWindows hscale) (scaleGroup hscale)
    (scaleT_pos hscale (by omega)) (by
      unfold scaleGroup
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcc) _)
    (by omega) hp
  refine ⟨⟨c,C,fee,hcapFee,?_,?_,hblock⟩,hcc⟩
  · intro k hk
    let i : Fin c := ⟨k,hk⟩
    have hb := C.partition_hi_le i
    have hl := C.partition_lo_le_hi i
    have hh' := activeCuts_cell_count U M hM i
    change (U.filter (fun j=>C.cut k≤ j.val ∧ j.val < C.cut (k+1))).card≤M at hh'
    rw [sliceActive_interval_card S a e he (C.cut k) (C.cut (k+1)) hb hl] at hh'
    exact hh'
  · rwa [show a+(e-a)=e by omega] at hpaid


/-- A group of actual blocks with the same chosen schedules in every
grade and every subsequent aggregate. -/
structure ScheduledGroup (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (D V : ℕ→Submodule K (Fin n→K)) (g h s : ℕ) where
  blocks : ℕ
  cuts : PhysicalCuts n blocks
  block : ∀ k : Fin blocks,ScheduledBlock F D V (cuts.cut k.val) (cuts.cut (k.val+1))
    g (scaleGroup h) (scaleT h) (scaleWindows h) (s/h)
  blocks_bound : h*blocks≤3*s
  active_bound : ∀ k : Fin blocks,((activePositions (D g) (V g)).filter
    (fun i=>cuts.cut k.val≤ i.val ∧ i.val < cuts.cut (k.val+1))).card≤h*s

theorem scheduledGroup_exists {p : ℕ} {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (h : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (g hscale : ℕ) (hh : 2≤hscale)
    (hs : 2*hscale≤Nat.sqrt (visiblePop p g)) (hp : g+scaleGroup hscale<p)
    (hc : scaleCells hscale+1≤p) :
    Nonempty (ScheduledGroup F (paidWordDefect A b p) (acWordSpace A) g hscale (Nat.sqrt (visiblePop p g))) := by
  let s := Nat.sqrt (visiblePop p g)
  let S := activePositions (paidWordDefect A b p g) (acWordSpace A g)
  have hS : S.card=visiblePop p g := paidWord_active_card h g (by omega)
  have hM : 0 < hscale*s := Nat.mul_pos (by omega) (by change 2*hscale≤s at hs; omega)
  let C := activeCuts S (hscale*s) hM
  let c := S.card/(hscale*s)+1
  have hblock (k : Fin c) :
      (S.filter (fun i=>C.cut k.val≤ i.val ∧ i.val < C.cut (k.val+1))).card≤hscale*s :=
    activeCuts_cell_count S (hscale*s) hM k
  have hW (k : Fin c) : ∃ W : ScheduledBlock F (paidWordDefect A b p) (acWordSpace A)
    (C.cut k.val) (C.cut (k.val+1)) g (scaleGroup hscale) (scaleT hscale) (scaleWindows hscale) (s/hscale),
      W.cells≤scaleCells hscale :=
    scheduledBlock_exists h hA _ _ g hscale s (C.partition_hi_le k) (C.partition_lo_le_hi k) hh hs hp hc (hblock k)
  choose W hW' using hW
  refine ⟨⟨c,C,W,?_,hblock⟩⟩
  change hscale*(S.card/(hscale*s)+1)≤3*s
  rw [hS]
  exact scale_block_count (visiblePop p g) hscale hh hs

def ScheduledBlock.Y {D V : ℕ→Submodule K (Fin n→K)} {a e g G T q M : ℕ}
    (B : ScheduledBlock F D V a e g G T q M) (u j : ℕ) : ℕ :=
  ∑ i∈runStarts B.cells (fun k=>B.fee u k≤1),
    runNumerator D V (a+B.cuts.cut i) (a+B.cuts.cut (runEnd B.cells (fun k=>B.fee u k≤1) i)) g j (g+G)

def ScheduledBlock.bad {D V : ℕ→Submodule K (Fin n→K)} {a e g G T q M : ℕ}
    (B : ScheduledBlock F D V a e g G T q M) (u : ℕ) : ℕ :=
  ((Finset.range B.cells).filter (fun k=>¬B.fee u k≤1)).card

theorem ScheduledBlock.Y_lower {D V : ℕ→Submodule K (Fin n→K)} {a e g G T q M : ℕ}
    (B : ScheduledBlock F D V a e g G T q M) (hae : a≤e)
    (hD : Monotone D) (hV : Monotone V) (hDV : ∀ j,D j≤V j)
    (u j : ℕ) (uJ : u < q) (hj : g≤j) (hj' : j≤g+G) :
    ((activePositions (D g) (V g)).filter (fun i=>a≤ i.val ∧ i.val < e)).card≤
      B.Y u j+3*sectionMarkCount D V a e g (g+G)+M*B.bad u := by
  have hh := block_numerator_lower B.cuts a g j (g+G) M D V hD hV hDV hj hj' (fun k=>B.fee u k≤1) (B.capActive)
  unfold ScheduledBlock.Y ScheduledBlock.bad
  rw [show a+(e-a)=e by omega] at hh
  convert hh using 1 <;> congr 3 <;> ext k <;> simp

theorem ScheduledBlock.bad_paid {D V : ℕ→Submodule K (Fin n→K)} {a e g G T q M : ℕ}
    (B : ScheduledBlock F D V a e g G T q M) (u : ℕ) (hu : u < q) :
    2*B.bad u≤∑ k∈Finset.range B.cells,B.fee u k := by
  have hh : (∑ k∈(Finset.range B.cells).filter (fun k=>¬B.fee u k≤1),B.fee u k)=2*B.bad u := by
    rw [show (∑ k∈(Finset.range B.cells).filter (fun k=>¬B.fee u k≤1),B.fee u k)=
      ∑ k∈(Finset.range B.cells).filter (fun k=>¬B.fee u k≤1),2 from Finset.sum_congr rfl (by
        intro k hk
        have hh := Finset.mem_filter.mp hk
        have hc := B.capFee u hu k (Finset.mem_range.mp hh.1)
        omega),Finset.sum_const,smul_eq_mul]
    exact Nat.mul_comm _ _
  rw [← hh]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Nat.zero_le _)

def ScheduledGroup.Yraw {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) : ℕ :=
  ∑ u∈Finset.range (scaleWindows h),∑ j∈Finset.range (scaleGroup h),∑ k : Fin Q.blocks,
    (Q.block k).Y u (g+j)

def ScheduledGroup.badRaw {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) : ℕ :=
  ∑ u∈Finset.range (scaleWindows h),∑ k : Fin Q.blocks,(Q.block k).bad u

def ScheduledGroup.feeRaw {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) : ℕ :=
  ∑ u∈Finset.range (scaleWindows h),∑ k : Fin Q.blocks,∑ l∈Finset.range (Q.block k).cells,(Q.block k).fee u l

theorem ScheduledGroup.sumMarkCount {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) (hD : Monotone D) (hV : Monotone V) :
    (∑ k : Fin Q.blocks,sectionMarkCount D V (Q.cuts.cut k.val) (Q.cuts.cut (k.val+1)) g (g+scaleGroup h))=
      windowMarks D V g (g+scaleGroup h) :=
  cellPartition_sectionMarkCount_sum Q.cuts.partition D V hD hV g (g+scaleGroup h) (by omega)

theorem ScheduledGroup.feeRaw_paid {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) (hD : Monotone D) (hV : Monotone V) :
    (scaleT h-27)*Q.feeRaw≤windowMarks D V g (g+scaleGroup h) := by
  unfold ScheduledGroup.feeRaw
  rw [Finset.sum_comm,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun k _=>(Q.block k).paid)).trans_eq (Q.sumMarkCount hD hV)

theorem ScheduledGroup.badRaw_paid {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) (hD : Monotone D) (hV : Monotone V) :
    2*(scaleT h-27)*Q.badRaw≤windowMarks D V g (g+scaleGroup h) := by
  have hb : 2*Q.badRaw≤Q.feeRaw := by
    unfold ScheduledGroup.badRaw ScheduledGroup.feeRaw
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun u hu=>Finset.sum_le_sum (fun k _=>(Q.block k).bad_paid u (Finset.mem_range.mp hu)))
  have h' := Nat.mul_le_mul_left (scaleT h-27) hb
  rw [← Nat.mul_assoc,Nat.mul_comm (scaleT h-27) 2] at h'
  exact h'.trans (Q.feeRaw_paid hD hV)


/-- Sum the block numerator lower estimates before normalizing. -/
theorem ScheduledGroup.Yraw_lower {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) (hD : Monotone D) (hV : Monotone V) (hDV : ∀ j,D j≤V j) :
    scaleWindows h*scaleGroup h*(activePositions (D g) (V g)).card≤
      Q.Yraw+3*(scaleWindows h*scaleGroup h)*windowMarks D V g (g+scaleGroup h)+
      scaleGroup h*(s/h)*Q.badRaw := by
  let m := windowMarks D V g (g+scaleGroup h)
  let a := (activePositions (D g) (V g)).card
  let G := scaleGroup h
  let q := scaleWindows h
  have hsum (u j : ℕ) (hu : u < q) (hj : j < G) :
      a≤(∑ k : Fin Q.blocks,(Q.block k).Y u (g+j))+3*m+(s/h)*(∑ k : Fin Q.blocks,(Q.block k).bad u) := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun k : Fin Q.blocks=>fun _=>
      (Q.block k).Y_lower (Q.cuts.mono (Nat.le_succ _)) hD hV hDV u (g+j) hu (by omega) (by omega))
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hh
    have ha := Q.cuts.sum_active_cells (activePositions (D g) (V g))
    rw [ha,Q.sumMarkCount hD hV] at hh
    exact hh
  have hj (u : ℕ) (hu : u < q) :
      G*a≤(∑ j∈Finset.range G,∑ k : Fin Q.blocks,(Q.block k).Y u (g+j))+
        3*G*m+G*(s/h)*(∑ k : Fin Q.blocks,(Q.block k).bad u) := by
    have hh := Finset.sum_le_sum (s:=Finset.range G) (fun j hj=>hsum u j hu (Finset.mem_range.mp hj))
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Finset.sum_add_distrib] at hh
    calc
      _≤_ := hh
      _=_ := by ring
  have hu := Finset.sum_le_sum (s:=Finset.range q) (fun u hu=>hj u (Finset.mem_range.mp hu))
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at hu
  change q*G*a≤Q.Yraw+3*(q*G)*m+G*(s/h)*Q.badRaw
  change q*(G*a)≤Q.Yraw+q*(3*G*m)+G*(s/h)*Q.badRaw at hu
  calc
    _=q*(G*a) := by ring
    _≤_ := hu
    _=_ := by ring

/-- Fixed-scale version of the local Y estimate, with an explicit
three-mark loss in units of 1/h. -/
theorem ScheduledGroup.Y_scaled_lower {D V : ℕ→Submodule K (Fin n→K)} {g h s : ℕ}
    (Q : ScheduledGroup F D V g h s) (hD : Monotone D) (hV : Monotone V) (hDV : ∀ j,D j≤V j)
    (hh : 2≤h) (hs : 3*h*scaleGroup h≤s) (ha : s*s≤(activePositions (D g) (V g)).card) :
    h*(scaleWindows h*s)*(scaleGroup h*s)≤
      h*Q.Yraw+3*(scaleWindows h*s)*windowMarks D V g (g+scaleGroup h) := by
  let G := scaleGroup h
  let T := scaleT h
  let q := scaleWindows h
  let m := windowMarks D V g (g+G)
  have hraw := Q.Yraw_lower hD hV hDV
  change q*G*(activePositions (D g) (V g)).card≤Q.Yraw+3*(q*G)*m+G*(s/h)*Q.badRaw at hraw
  have hfee := scale_fee_ratio h hh
  change h*G≤(h+4)*(q*(T-27)) at hfee
  have hG : G≤4*(q*(T-27)) := by
    have h' : (h+4)*(q*(T-27))≤(4*h)*(q*(T-27)) := Nat.mul_le_mul_right _ (by omega)
    have h'' := hfee.trans h'
    rw [show 4*h*(q*(T-27))=h*(4*(q*(T-27))) by ring] at h''
    exact Nat.le_of_mul_le_mul_left h'' (by omega)
  have hbad := Q.badRaw_paid hD hV
  change 2*(T-27)*Q.badRaw≤m at hbad
  have hM : h*(s/h)≤s := Nat.mul_div_le _ _
  have h₁ : h*(3*(q*G)*m)≤q*s*m := by
    calc
      _=q*(3*h*G)*m := by ring
      _≤_ := Nat.mul_le_mul_right m (Nat.mul_le_mul_left q hs)
  have h₂ : h*(G*(s/h)*Q.badRaw)≤2*(q*s)*m := by
    calc
      _=(h*(s/h))*G*Q.badRaw := by ring
      _≤s*(4*(q*(T-27)))*Q.badRaw := Nat.mul_le_mul_right _ (Nat.mul_le_mul hM hG)
      _=2*(q*s)*(2*(T-27)*Q.badRaw) := by ring
      _≤_ := Nat.mul_le_mul_left _ hbad
  have hstart : h*(q*G*(s*s))≤h*(Q.Yraw+3*(q*G)*m+G*(s/h)*Q.badRaw) :=
    Nat.mul_le_mul_left h ((Nat.mul_le_mul_left (q*G) ha).trans hraw)
  change h*(q*s)*(G*s)≤h*Q.Yraw+3*(q*s)*m
  calc
    _=h*(q*G*(s*s)) := by ring
    _≤_ := hstart
    _≤h*Q.Yraw+q*s*m+2*(q*s)*m := by
      rw [Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add (Nat.add_le_add_left h₁ _) h₂
    _=_ := by ring

end
end RKResearch.Certified.Graded.Chronological
