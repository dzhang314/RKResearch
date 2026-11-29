module

public import RKCert.ReviewedNative.DIRK11RealOrdinaryNodes
public import RKCert.ReviewedNative.DIRK11ReverseGhostProducer
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Bind the true Radau clocks and the distinct physical stage
positions. The weighted and dirty stages at a remain separate. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

open RealInterval.IntegerTrace Polynomial
open Jacobi Jacobi.Reverse13
open scoped Polynomial Matrix

noncomputable def ξ : ℝ := (6+Real.sqrt 6)/10
noncomputable def υ : ℝ := (6-Real.sqrt 6)/10

theorem radau_sum : ξ+υ=6/5 := by unfold ξ υ; ring

theorem radau_prod : ξ*υ=3/10 := by
  unfold ξ υ
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]

private theorem sqrt_bounds : (12/5:ℝ)<Real.sqrt 6 ∧ Real.sqrt 6<5/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  have z : 0≤Real.sqrt 6 := Real.sqrt_nonneg _
  constructor
  · by_contra! e
    have m := mul_nonneg (sub_nonneg.mpr e) (show 0≤(12/5:ℝ)+Real.sqrt 6 by linarith)
    nlinarith only [h,m]
  · by_contra! e
    have m := mul_nonneg (sub_nonneg.mpr e) (show 0≤Real.sqrt 6+(5/2:ℝ) by linarith)
    nlinarith only [h,m]

theorem radau_ranges : 84/100<ξ ∧ ξ<85/100 ∧ 35/100<υ ∧ υ<36/100 := by
  unfold ξ υ
  exact ⟨by linarith [sqrt_bounds.1],by linarith [sqrt_bounds.2],
    by linarith [sqrt_bounds.2],by linarith [sqrt_bounds.1]⟩

noncomputable def oClock (x : Contact.Inputs) : ℝ := x.z⁻¹
noncomputable def stageA (x : Contact.Inputs) : ℝ := x.z*x.a
noncomputable def leg (x : Contact.Inputs) : ℝ := 1-stageA x
noncomputable def revRadau (x : Contact.Inputs) (u : ℝ) := (1-leg x*u)/x.z

noncomputable def xs {x : Contact.Inputs} (n : OrdinaryNodes x) : Vec :=
  ![0,n.j,n.k,n.l,1,x.r,Contact.secondRootClock x,Contact.thirdRootClock x,
    x.a,revRadau x ξ,revRadau x υ,x.a,oClock x]

noncomputable def ts {x : Contact.Inputs} (n : OrdinaryNodes x) : Vec :=
  physicalClock x.z (xs n)

def pure7 : Fin 7↪Stage :=
  ⟨fun j => ⟨if j.val<5 then j.val else if j.val=5 then 8 else 12,by have h := j.isLt; split <;> (try split) <;> omega⟩,
    fun i j e => Fin.ext (by
      have h := congrArg Fin.val e
      change (if i.val<5 then i.val else if i.val=5 then 8 else 12)=
        (if j.val<5 then j.val else if j.val=5 then 8 else 12) at h
      have := i.isLt
      have := j.isLt
      by_cases a : i.val<5 <;> by_cases b : j.val<5 <;>
        by_cases c : i.val=5 <;> by_cases d : j.val=5 <;> simp [a,b,c,d] at h <;> omega)⟩

def pure6 : Fin 6↪Stage := (Fin.castLEEmb (by decide : 6≤7)).trans pure7

def unknown : Fin 6↪Stage :=
  ⟨fun i => if h : i.val<5 then ghosts ⟨i.val,h⟩ else 12,
    fun i j e => Fin.ext (by
      have h := congrArg Fin.val e
      by_cases a : i.val<5 <;> by_cases b : j.val<5
      · have c : ghosts ⟨i.val,a⟩=ghosts ⟨j.val,b⟩ := by simpa [a,b] using e
        exact congrArg (fun t : Fin 5 => t.val) (ghosts.injective c)
      · have c : (ghosts ⟨i.val,a⟩).val=12 := by simpa [a,b] using h
        rw [ghosts_val] at c
        split at c <;> omega
      · have c : 12=(ghosts ⟨j.val,b⟩).val := by simpa [a,b] using h
        rw [ghosts_val] at c
        split at c <;> omega
      · have := i.isLt
        have := j.isLt
        omega)⟩

/-- The only repeated clock is deliberately at physical slots 8 and 11. -/
def samePair (i j : Stage) : Prop := (i=j ∨ (i=8 ∧ j=11) ∨ (i=11 ∧ j=8))

instance (i j : Stage) : Decidable (samePair i j) := by
  unfold samePair
  infer_instance

private def lo : Stage→ℚ :=
  ![0,1/10,3/2,2003/1000,1,79/100,-71/100,2,47/100,7/10,158/100,47/100,221/100]
private def hi : Stage→ℚ :=
  ![0,1/5,157/100,21/10,1,8/10,-7/10,2002/1000,48/100,78/100,17/10,48/100,224/100]

private theorem disj (i j : Stage) :
    ¬samePair i j → hi i<lo j ∨ hi j<lo i := by decide +kernel +revert

theorem z_small (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    45/100<x.z ∧ x.z<451/1000 := by
  have e := (Contact.Sweep.b0.covers_iff _).mp d.z
  exact ⟨(show (45/100:ℝ)<Contact.Sweep.b0.lowerPoint by norm_num [Contact.Sweep.b0,Box.lowerPoint,scale]).trans_le e.1,
    e.2.trans_lt (show Contact.Sweep.b0.upperPoint<(451/1000:ℝ) by norm_num [Contact.Sweep.b0,Box.upperPoint,scale])⟩

theorem zpos (x : Contact.Inputs) (d : Contact.Sweep.Domain x) : 0<x.z := by
  linarith [(z_small x d).1]

theorem origin_one {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x) :
    ts n 12=1 := mul_inv_cancel₀ (zpos x d).ne'

theorem pure_alignment {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x) :
    ts n∘pure7=n.pureClock := by
  ext j
  fin_cases j
  · change x.z*0=0; ring
  · rfl
  · rfl
  · rfl
  · change x.z*1=x.z; ring
  · rfl
  · exact origin_one n d

private theorem r_bounds (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    79/100<x.r ∧ x.r<8/10 := by
  have e := (Contact.Sweep.b3.covers_iff _).mp d.r
  exact ⟨(show (79/100:ℝ)<Contact.Sweep.b3.lowerPoint by norm_num [Contact.Sweep.b3,Box.lowerPoint,scale]).trans_le e.1,
    e.2.trans_lt (show Contact.Sweep.b3.upperPoint<(8/10:ℝ) by norm_num [Contact.Sweep.b3,Box.upperPoint,scale])⟩

private theorem s_bounds (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    -71/100<Contact.secondRootClock x ∧ Contact.secondRootClock x< -7/10 := by
  have e := (Contact.Sweep.b130.covers_iff _).mp (Contact.Sweep.covered130 d)
  exact ⟨(show (-71/100:ℝ)<Contact.Sweep.b130.lowerPoint by norm_num [Contact.Sweep.b130,Box.lowerPoint,scale]).trans_le e.1,
    e.2.trans_lt (show Contact.Sweep.b130.upperPoint<(-7/10:ℝ) by norm_num [Contact.Sweep.b130,Box.upperPoint,scale])⟩

private theorem tau_bounds (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    2<Contact.thirdRootClock x ∧ Contact.thirdRootClock x<2002/1000 := by
  let q := Contact.v492 x
  let p := Contact.v491 x
  let r := x.r
  let s := Contact.secondRootClock x
  have qe := (Contact.Sweep.b492.covers_iff _).mp (Contact.Sweep.covered492 d)
  have pe := (Contact.Sweep.b491.covers_iff _).mp (Contact.Sweep.covered491 d)
  have re := (Contact.Sweep.b3.covers_iff _).mp d.r
  have se := (Contact.Sweep.b130.covers_iff _).mp (Contact.Sweep.covered130 d)
  have ql : (-283055/1000000:ℝ)<q :=
    (show (-283055/1000000:ℝ)<Contact.Sweep.b492.lowerPoint by norm_num [Contact.Sweep.b492,Box.lowerPoint,scale]).trans_le qe.1
  have qu : q<(-283054/1000000:ℝ) :=
    qe.2.trans_lt (show Contact.Sweep.b492.upperPoint<(-283054/1000000:ℝ) by norm_num [Contact.Sweep.b492,Box.upperPoint,scale])
  have pl : (590709/1000000:ℝ)<p :=
    (show (590709/1000000:ℝ)<Contact.Sweep.b491.lowerPoint by norm_num [Contact.Sweep.b491,Box.lowerPoint,scale]).trans_le pe.1
  have pu : p<(590710/1000000:ℝ) :=
    pe.2.trans_lt (show Contact.Sweep.b491.upperPoint<(590710/1000000:ℝ) by norm_num [Contact.Sweep.b491,Box.upperPoint,scale])
  have rl : (793789/1000000:ℝ)<r :=
    (show (793789/1000000:ℝ)<Contact.Sweep.b3.lowerPoint by norm_num [Contact.Sweep.b3,Box.lowerPoint,scale]).trans_le re.1
  have ru : r<(793790/1000000:ℝ) :=
    re.2.trans_lt (show Contact.Sweep.b3.upperPoint<(793790/1000000:ℝ) by norm_num [Contact.Sweep.b3,Box.upperPoint,scale])
  have sl : (-707442/1000000:ℝ)<s :=
    (show (-707442/1000000:ℝ)<Contact.Sweep.b130.lowerPoint by norm_num [Contact.Sweep.b130,Box.lowerPoint,scale]).trans_le se.1
  have su : s<(-707441/1000000:ℝ) :=
    se.2.trans_lt (show Contact.Sweep.b130.upperPoint<(-707441/1000000:ℝ) by norm_num [Contact.Sweep.b130,Box.upperPoint,scale])
  have qn : q<0 := qu.trans (by norm_num)
  have h1 : 20869/10000<(-p)/q := (lt_div_iff_of_neg qn).mpr (by linarith only [pl,ql])
  have h2 : (-p)/q<20870/10000 := (div_lt_iff_of_neg qn).mpr (by linarith only [pu,qu])
  change 2<(-p)/q-r-s ∧ (-p)/q-r-s<2002/1000
  constructor <;> linarith only [h1,h2,rl,ru,sl,su]

private theorem leg_bounds (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    78/100<leg x ∧ leg x<79/100 := by
  have z := z_small x d
  have a := a_actual_bounds x d
  have m1 : (45/100:ℝ)*(47/100)<x.z*x.a :=
    mul_lt_mul (by linarith [z.1] : (45/100:ℝ)<x.z) a.1.le (by norm_num) (zpos x d).le
  have m2 : x.z*x.a<(451/1000:ℝ)*(48/100) :=
    mul_lt_mul z.2 a.2.le (by linarith [a.1]) (by norm_num)
  unfold leg stageA
  constructor <;> linarith

private theorem radau_positions (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    (7/10<revRadau x ξ ∧ revRadau x ξ<78/100) ∧
    (158/100<revRadau x υ ∧ revRadau x υ<17/10) := by
  obtain ⟨xm,xM,ym,yM⟩ := radau_ranges
  obtain ⟨qm,qM⟩ := leg_bounds x d
  obtain ⟨zm,zM⟩ := z_small x d
  have q : 0≤leg x := by linarith
  have Xlo : (78/100:ℝ)*(84/100)<leg x*ξ := mul_lt_mul qm xm.le (by norm_num) q
  have Xhi : leg x*ξ<(79/100:ℝ)*(85/100) := mul_lt_mul qM xM.le (by linarith) (by norm_num)
  have Ylo : (78/100:ℝ)*(35/100)<leg x*υ := mul_lt_mul qm ym.le (by norm_num) q
  have Yhi : leg x*υ<(79/100:ℝ)*(36/100) := mul_lt_mul qM yM.le (by linarith) (by norm_num)
  simp only [revRadau,lt_div_iff₀ (zpos x d),div_lt_iff₀ (zpos x d)]
  exact ⟨⟨by linarith only [zM,Xhi],by linarith only [zm,Xlo]⟩,
    ⟨by linarith only [zM,Yhi],by linarith only [zm,Ylo]⟩⟩

private theorem slot_bounds {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x) (i : Stage) :
    (lo i:ℝ)≤xs n i ∧ xs n i≤(hi i:ℝ) := by
  have aa := a_actual_bounds x d
  have rr := r_bounds x d
  have ss := s_bounds x d
  have tt := tau_bounds x d
  have rad := radau_positions x d
  obtain ⟨zm,zM⟩ := z_small x d
  have o : (221/100:ℝ)<oClock x ∧ oClock x<224/100 := by
    unfold oClock
    rw [←one_div,lt_div_iff₀ (zpos x d),div_lt_iff₀ (zpos x d)]
    exact ⟨by linarith only [zM],by linarith only [zm]⟩
  have j := (OrdinaryBounds.JBox.covers_iff _).mp n.jBox
  have k := (OrdinaryBounds.KBox.covers_iff _).mp n.kBox
  have l := (OrdinaryBounds.LBox.covers_iff _).mp n.lBox
  have jb : (1/10:ℝ)≤n.j ∧ n.j≤1/5 := by
    constructor
    · exact (show (1/10:ℝ)≤OrdinaryBounds.JBox.lowerPoint by norm_num [OrdinaryBounds.JBox,Box.lowerPoint,scale]).trans j.1
    · exact j.2.trans (by norm_num [OrdinaryBounds.JBox,Box.upperPoint,scale])
  have kb : (3/2:ℝ)≤n.k ∧ n.k≤157/100 := by
    constructor
    · exact (show (3/2:ℝ)≤OrdinaryBounds.KBox.lowerPoint by norm_num [OrdinaryBounds.KBox,Box.lowerPoint,scale]).trans k.1
    · exact k.2.trans (by norm_num [OrdinaryBounds.KBox,Box.upperPoint,scale])
  have lb : (2003/1000:ℝ)≤n.l ∧ n.l≤21/10 := by
    constructor
    · exact (show (2003/1000:ℝ)≤OrdinaryBounds.LBox.lowerPoint by norm_num [OrdinaryBounds.LBox,Box.lowerPoint,scale]).trans l.1
    · exact l.2.trans (by norm_num [OrdinaryBounds.LBox,Box.upperPoint,scale])
  fin_cases i <;> simp only [lo,hi,xs,Matrix.cons_val_zero',Matrix.cons_val_succ',Rat.cast_div,
    Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one]
  · simp
  · exact jb
  · exact kb
  · exact lb
  · simp
  · exact ⟨rr.1.le,rr.2.le⟩
  · exact ⟨ss.1.le,ss.2.le⟩
  · exact ⟨tt.1.le,tt.2.le⟩
  · exact ⟨aa.1.le,aa.2.le⟩
  · exact ⟨rad.1.1.le,rad.1.2.le⟩
  · exact ⟨rad.2.1.le,rad.2.2.le⟩
  · exact ⟨aa.1.le,aa.2.le⟩
  · exact ⟨o.1.le,o.2.le⟩

theorem clocks_separate {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (i j : Stage) (h : ¬samePair i j) : xs n i≠xs n j := by
  obtain ⟨a,b⟩ := slot_bounds n d i
  obtain ⟨c,e⟩ := slot_bounds n d j
  rcases disj i j h with u|u
  · have q : (hi i:ℝ)<(lo j:ℝ) := by exact_mod_cast u
    exact (b.trans_lt (q.trans_le c)).ne
  · have q : (hi j:ℝ)<(lo i:ℝ) := by exact_mod_cast u
    exact (e.trans_lt (q.trans_le a)).ne'

theorem physical_clocks_separate {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (i j : Stage) (h : ¬samePair i j) : ts n i≠ts n j := by
  intro e
  exact clocks_separate n d i j h (mul_left_cancel₀ (zpos x d).ne' e)

end RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.physical_clocks_separate
