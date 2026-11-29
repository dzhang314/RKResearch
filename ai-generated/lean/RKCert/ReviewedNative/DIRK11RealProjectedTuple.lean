module

public import RKCert.ReviewedNative.DIRK11RealRootSelections

@[expose] public section

/-! The guarded real scalar tuple in the explicit prefix/contact
arithmetic. Later algebra still identifies the quotient registers
and assembles the sparse real Runge--Kutta matrix. -/
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix

open Set
open scoped Polynomial
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false

noncomputable abbrev ZDomain := Icc Contact.zLeft Contact.zRight
noncomputable abbrev ADomain := Icc FullA.lowerPoint FullA.upperPoint
noncomputable abbrev PDomain := Icc FullP.lowerPoint FullP.upperPoint
noncomputable abbrev RDomain := Icc FullR.lowerPoint FullR.upperPoint

private theorem cZ (z : ZDomain) : FullZ.covers z := (FullZ.covers_iff _).2 z.property
private theorem cA (a : ADomain) : FullA.covers a := (FullA.covers_iff _).2 a.property
private theorem cP (p : PDomain) : FullP.covers p := (FullP.covers_iff _).2 p.property
private theorem cR (r : RDomain) : FullR.covers r := (FullR.covers_iff _).2 r.property

private theorem refined_coverage {large small : Box} {q : ℝ→Prop}
    (candidate : Icc large.lowerPoint large.upperPoint) (paid : q candidate)
    (full : ∃! x : Icc large.lowerPoint large.upperPoint, q x)
    (refined : ∃! x : Icc small.lowerPoint small.upperPoint, q x)
    (l : large.lo≤small.lo) (u : small.hi≤large.hi) :
    small.covers candidate := by
  obtain ⟨h,hh,_⟩ := refined
  have hc : small.covers h := (small.covers_iff _).2 h.property
  have hL : (large.lo:ℝ)≤(small.lo:ℝ) := by exact_mod_cast l
  have hU : (small.hi:ℝ)≤(large.hi:ℝ) := by exact_mod_cast u
  have hbc : large.covers h := ⟨hL.trans hc.1,hc.2.trans hU⟩
  let largeH : Icc large.lowerPoint large.upperPoint := ⟨h,(large.covers_iff _).1 hbc⟩
  have e : candidate=largeH := full.unique paid hh
  rw [e]
  exact hc

private theorem left_boxes (a : ADomain) (p : PDomain) (r : RDomain)
    (aq : (QZ Contact.zLeft).eval (a:ℝ)=0)
    (pq : (PZA Contact.zLeft a).eval (p:ℝ)=0)
    (rq : (FZAP Contact.zLeft a p).eval (r:ℝ)=0) :
    Contact.End0.Domain ⟨Contact.zLeft,a,p,r⟩ := by
  have z : LeftZ.covers Contact.zLeft := LeftZ.lower_covers (by decide +kernel)
  let f : ZDomain := ⟨Contact.zLeft,⟨le_rfl,Contact.z_bounds.le⟩⟩
  have ha : LeftA.covers a := refined_coverage (large:=FullA) (small:=LeftA)
    (q:=fun x => (QZ Contact.zLeft).eval x=0) a aq (FullQRoot Contact.zLeft (cZ f))
    (LeftQRoot Contact.zLeft z) (by decide +kernel) (by decide +kernel)
  have hp : LeftP.covers p := refined_coverage (large:=FullP) (small:=LeftP)
    (q:=fun x => (PZA Contact.zLeft a).eval x=0) p pq (FullPRoot Contact.zLeft a (cZ f) (cA a))
    (LeftPRoot Contact.zLeft a z ha) (by decide +kernel) (by decide +kernel)
  have hr : LeftR.covers r := refined_coverage (large:=FullR) (small:=LeftR)
    (q:=fun x => (FZAP Contact.zLeft a p).eval x=0) r rq (FullFRoot Contact.zLeft a p (cZ f) (cA a) (cP p))
    (LeftFRoot Contact.zLeft a p z ha hp) (by decide +kernel) (by decide +kernel)
  exact ⟨z,ha,hp,hr⟩

private theorem right_boxes (a : ADomain) (p : PDomain) (r : RDomain)
    (aq : (QZ Contact.zRight).eval (a:ℝ)=0)
    (pq : (PZA Contact.zRight a).eval (p:ℝ)=0)
    (rq : (FZAP Contact.zRight a p).eval (r:ℝ)=0) :
    Contact.End1.Domain ⟨Contact.zRight,a,p,r⟩ := by
  have z : RightZ.covers Contact.zRight := RightZ.lower_covers (by decide +kernel)
  let f : ZDomain := ⟨Contact.zRight,⟨Contact.z_bounds.le,le_rfl⟩⟩
  have ha : RightA.covers a := refined_coverage (large:=FullA) (small:=RightA)
    (q:=fun x => (QZ Contact.zRight).eval x=0) a aq (FullQRoot Contact.zRight (cZ f))
    (RightQRoot Contact.zRight z) (by decide +kernel) (by decide +kernel)
  have hp : RightP.covers p := refined_coverage (large:=FullP) (small:=RightP)
    (q:=fun x => (PZA Contact.zRight a).eval x=0) p pq (FullPRoot Contact.zRight a (cZ f) (cA a))
    (RightPRoot Contact.zRight a z ha) (by decide +kernel) (by decide +kernel)
  have hr : RightR.covers r := refined_coverage (large:=FullR) (small:=RightR)
    (q:=fun x => (FZAP Contact.zRight a p).eval x=0) r rq (FullFRoot Contact.zRight a p (cZ f) (cA a) (cP p))
    (RightFRoot Contact.zRight a p z ha hp) (by decide +kernel) (by decide +kernel)
  exact ⟨z,ha,hp,hr⟩

/-- Native real solution of the four named arithmetic source
equations, with explicit strict z interval and all three roots of
the calibrated contact cubic. No existence premise is left on
this scalar result. The source polynomials SPg and the tableau
must still be identified with these arithmetic registers. -/
theorem exists_real_projected_tuple :
    ∃ w : Contact.Inputs, w.z∈Ioo Contact.zLeft Contact.zRight ∧ Contact.Sweep.Domain w ∧
      (QZ w.z).eval w.a=0 ∧ (PZA w.z w.a).eval w.p=0 ∧
      (FZAP w.z w.a w.p).eval w.r=0 ∧ Contact.value w=0 ∧
      (Contact.Gamma w).eval w.r=0 ∧
      (Contact.Gamma w).eval (Contact.secondRootClock w)=0 ∧
      (Contact.Gamma w).eval (Contact.thirdRootClock w)=0 := by
  classical
  let qa : ZDomain×ADomain→ℝ := fun x => (QZ x.1).eval (x.2:ℝ)
  let pp : (ZDomain×ADomain)×PDomain→ℝ := fun x => (PZA x.1.1 x.1.2).eval (x.2:ℝ)
  let rr : ((ZDomain×ADomain)×PDomain)×RDomain→ℝ := fun x =>
    (FZAP x.1.1.1 x.1.1.2 x.1.2).eval (x.2:ℝ)
  have hqa : Continuous qa :=
    continuousQ _ _ (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
      (fun j => cZ j.1) (fun j => cA j.2)
  have hpp : Continuous pp :=
    continuousP _ _ _ (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
      (continuous_subtype_val.comp continuous_snd) (fun j => cZ j.1.1) (fun j => cA j.1.2) (fun j => cP j.2)
  have hrr : Continuous rr :=
    continuousF _ _ _ _ (continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))
      (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
      (continuous_subtype_val.comp continuous_snd)
      (fun j => cZ j.1.1.1) (fun j => cA j.1.1.2) (fun j => cP j.1.2) (fun j => cR j.2)
  have hs1 (z : ZDomain) : ∃! x : ADomain, qa (z,x)=0 := FullQRoot (z:ℝ) (cZ z)
  have hs2 (z : ZDomain×ADomain) : ∃! x : PDomain, pp (z,x)=0 := FullPRoot (z.1:ℝ) (z.2:ℝ) (cZ z.1) (cA z.2)
  have hs3 (z : (ZDomain×ADomain)×PDomain) : ∃! x : RDomain, rr (z,x)=0 :=
    FullFRoot (z.1.1:ℝ) (z.1.2:ℝ) (z.2:ℝ) (cZ z.1.1) (cA z.1.2) (cP z.2)
  letI : CompactSpace ADomain := compactSpace_Icc FullA.lowerPoint FullA.upperPoint
  letI : CompactSpace PDomain := compactSpace_Icc FullP.lowerPoint FullP.upperPoint
  letI : CompactSpace RDomain := compactSpace_Icc FullR.lowerPoint FullR.upperPoint
  obtain ⟨a,ac,aq⟩ := Branch.continuous_root_selection (X:=ZDomain) (Y:=ADomain) qa hqa hs1
  obtain ⟨p,pc,pq⟩ := Branch.continuous_root_selection (Y:=PDomain) pp hpp hs2
  obtain ⟨r,rc,rq⟩ := Branch.continuous_root_selection (Y:=RDomain) rr hrr hs3
  let ap : ZDomain→ZDomain×ADomain := fun z => (z,a z)
  let apr : ZDomain→(ZDomain×ADomain)×PDomain := fun z => (ap z,p (ap z))
  have cap : Continuous ap := continuous_id.prodMk ac
  have capr : Continuous apr := cap.prodMk (pc.comp cap)
  let A : ZDomain→ℝ := fun z => a z
  let P : ZDomain→ℝ := fun z => p (ap z)
  let R : ZDomain→ℝ := fun z => r (apr z)
  let out (f : ZDomain→ℝ) (z : ℝ) := if h : z∈Icc Contact.zLeft Contact.zRight then f ⟨z,h⟩ else 0
  have out_in (f : ZDomain→ℝ) (z : ZDomain) : out f z = f z := by
    unfold out
    rw [dif_pos z.property]
  have cout (f : ZDomain→ℝ) (fc : Continuous f) : ContinuousOn (out f) (Icc Contact.zLeft Contact.zRight) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : ZDomain => out f z)
    rw [show (fun z : ZDomain => out f z)=f from funext (out_in f)]
    exact fc
  let X (z : ZDomain) : Contact.Inputs := ⟨z,A z,P z,R z⟩
  have Xdom (z : ZDomain) : Contact.Sweep.Domain (X z) :=
    ⟨cZ z,cA (a z),cP (p (ap z)),cR (r (apr z))⟩
  have Xeq (z : ZDomain) : Contact.through (out A) (out P) (out R) z = X z := by
    simp only [Contact.through,X,out_in]
  let l : ZDomain := ⟨Contact.zLeft,⟨le_rfl,Contact.z_bounds.le⟩⟩
  let u : ZDomain := ⟨Contact.zRight,⟨Contact.z_bounds.le,le_rfl⟩⟩
  have Xl : Contact.End0.Domain (X l) :=
    left_boxes (a l) (p (ap l)) (r (apr l)) (aq l) (pq (ap l)) (rq (apr l))
  have Xu : Contact.End1.Domain (X u) :=
    right_boxes (a u) (p (ap u)) (r (apr u)) (aq u) (pq (ap u)) (rq (apr u))
  have E := Contact.exists_contact_of_selection (out A) (out P) (out R)
    (cout A (continuous_subtype_val.comp ac))
    (cout P (continuous_subtype_val.comp (pc.comp cap)))
    (cout R (continuous_subtype_val.comp (rc.comp capr)))
    (fun z hz => (Xeq ⟨z,hz⟩).symm ▸ Xdom ⟨z,hz⟩)
    ((Xeq l).symm ▸ Xl) ((Xeq u).symm ▸ Xu)
  obtain ⟨z,hz,mark,_⟩ := E
  let zz : ZDomain := ⟨z,⟨hz.1.le,hz.2.le⟩⟩
  have hmark : Contact.value (X zz)=0 := by rw [←Xeq]; exact mark
  exact ⟨X zz,hz,Xdom zz,aq zz,pq (ap zz),rq (apr zz),hmark,Contact.Sweep.gamma_roots (Xdom zz) hmark⟩

end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix

#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.exists_real_projected_tuple
