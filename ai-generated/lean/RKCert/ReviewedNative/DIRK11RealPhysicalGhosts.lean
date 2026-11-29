module

public import RKCert.ReviewedNative.DIRK11RealPhysicalModel

@[expose] public section

/-! Bind both exact contact markers to the actual sparse V solve.
The dirty barycentric row has no remaining signed or weighted read. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

open RealInterval.IntegerTrace Polynomial
open Jacobi Jacobi.Reverse13
open scoped Polynomial Matrix BigOperators

theorem hmass_off {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (live : MassLive n) (i : Stage) (h : i∉Set.range ghosts) : hmass n d live i=0 :=
  (massGeometry n d live).barycentric_off i h

theorem fixed_off {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (live : MassLive n) (i j : Stage) (hd : j≠11) (hg : j∉Set.range ghosts) : fixed n d live i j=0 := by
  have h9 : j≠9 := fun e => hg ⟨3,e.symm⟩
  have h10 : j≠10 := fun e => hg ⟨4,e.symm⟩
  unfold fixed
  split_ifs <;> simp [unit,h9,h10,hd,hmass_off n d live j hg,smul_eq_mul]

theorem fixed_lower {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (live : MassLive n) (i j : Stage) (lt : i<j) : fixed n d live i j=0 := by
  have h : i.val<j.val := lt
  have h9 : i=9 → j≠9 := fun e f => by rw [e,f] at h; omega
  have h10 : i=10 → j≠10 := fun e f => by rw [e,f] at h; omega
  have h910 : i=10 → j≠9 := fun e f => by rw [e,f] at h; omega
  have h11 : i=11 → j≠11 := fun e f => by rw [e,f] at h; omega
  have h12 : i≠12 := fun e => by rw [e] at h; have := j.isLt; omega
  have hgh : i=11 → j∉Set.range ghosts := by
    intro e
    rintro ⟨k,rfl⟩
    rw [e,ghosts_val] at h
    have := k.isLt
    split at h <;> omega
  unfold fixed
  rw [ite_eq_right h12]
  split_ifs with e9 e10 e11
  · simp [unit,h9 e9]
  · simp [unit,h10 e10,h910 e10]
  · simp [unit,h11 e11,hmass_off n d live j (hgh e11),smul_eq_mul]
  · rfl

theorem base_lower {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (live : MassLive n) : (base n d live).IsLowerTriangular := by
  intro i j h
  change (weightedChart n d live).skeleton i j+fixed n d live i j=0
  rw [(weightedChart n d live).skeleton_lower h,fixed_lower n d live i j h,add_zero]

theorem base_weighted {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (live : MassLive n) (i : Stage) (k : ℕ) :
    dot (base n d live i) (power (w n) (xs n) k)=
      dot ((weightedChart n d live).skeleton i) (power (w n) (xs n) k) := by
  rw [base,dot_add]
  have e : dot (fixed n d live i) (power (w n) (xs n) k)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j=11
    · subst j; simp [power,w_dirty]
    by_cases g : j∈Set.range ghosts
    · obtain ⟨j,rfl⟩ := g
      simp [power,w_ghost]
    · simp [fixed_off n d live i j h g]
  rw [e,add_zero]

private theorem taps_zero (C : WeightedChart) : C.weightRow (n:=4) (by decide) 0=0 := by
  unfold WeightedChart.weightRow taps
  have h : (fun j : Fin 4 => solveMoments (C.x∘ord 4 (by decide)) 0 j/(C.b (ord 4 (by decide) j)*C.x (ord 4 (by decide) j)^1))=0 := by
    funext j
    simp [solveMoments]
  rw [h]
  funext j
  by_cases g : j∈Set.range (ord 4 (by decide))
  · obtain ⟨i,rfl⟩ := g; rw [place_on]; rfl
  · rw [place_off _ _ _ g]; rfl

theorem skeleton_dirty_zero {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (live : MassLive n) : (weightedChart n d live).skeleton 11=0 := by
  let C := weightedChart n d live
  have wb : C.b 11=0 := w_dirty n
  have gb : C.g 11=0 := mass_dirty n
  have a : C.aTap 11=0 := by change aTap x 11=0; norm_num [aTap]
  have moment : ∀ k, C.moment 11 k=0 := by intro k; simp [WeightedChart.moment,wb]
  have target : (fun k => C.target 11 k-C.aTap 11*(power C.b C.x ((k:ℕ)+1)) 8)=0 := by
    funext k
    simp [WeightedChart.target,moment,gb,a]
  have raw : C.raw 11=0 := by
    rw [C.raw_late 11 (by decide),WeightedChart.late,target,taps_zero,a]
    ext j
    simp [unit]
  change C.skeleton 11=0
  rw [WeightedChart.skeleton,raw,moment]
  ext j
  simp [unit,dot]

private theorem dirty_dot {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (live : MassLive n) (k : Fin 3) :
    dot (hmass n d live) (power (Vvec n) (xs n) (k:ℕ))=0 := by
  let H := hmass n d live
  let S := massGeometry n d live
  have b : H∈band 12 (w n) (masses n) (ts n) 4 :=
    S.barycentric_mem origin_ne_ghost (w_ghost n)
  have eq := (mem_band.mp b).2.2.2 (k:ℕ) (by have := k.isLt; omega)
  rw [read_eq_moment] at eq
  apply (mul_right_cancel₀ (pow_ne_zero (k:ℕ) (zpos x d).ne') : _)
  change (∑ j, H j*(Vvec n j*(xs n j)^(k:ℕ)))*x.z^(k:ℕ)=0*x.z^(k:ℕ)
  rw [Finset.sum_mul,zero_mul,←eq]
  apply Finset.sum_congr rfl
  intro j _
  change (H j*(Vvec n j*(xs n j)^(k:ℕ)))*x.z^(k:ℕ)=(masses n j*H j)*(x.z*xs n j)^(k:ℕ)
  by_cases h : j∈Set.range ghosts
  · obtain ⟨i,rfl⟩ := h
    rw [V_at_ghost,mul_pow]
    ring
  · have e : H j=0 := hmass_off n d live j h
    rw [e,zero_mul,mul_zero,zero_mul,zero_mul]

theorem fixed_read_actual {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (live : MassLive n) (cond : (RootPrefix.PZA x.z x.a).eval x.p=0)
    (i : Stage) (hs : i.val<5 ∨ i=11) (k : Fin 3) :
    dot (base n d live i) (power (Vvec n) (xs n) (k:ℕ))=vTarget n i k := by
  rcases hs with h|rfl
  · rw [base_early n d live i (h.trans (by decide))]
    have e : dot ((weightedChart n d live).skeleton i) (power (Vvec n) (xs n) (k:ℕ))=0 := by
      apply Finset.sum_eq_zero
      intro j _
      change (weightedChart n d live).skeleton i j*(Vvec n j*(xs n j)^(k:ℕ))=0
      by_cases h4 : j.val<4
      · rw [V_at_small n j h4,zero_mul,mul_zero]
      by_cases g : i<j
      · rw [(weightedChart n d live).skeleton_lower g,zero_mul]
      have eo : i=4 ∧ j=4 := by
        change ¬i.val<j.val at g
        exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
      rw [eo.1,eo.2,(fourth_source_actual n d live cond).1,zero_mul]
    rw [e]
    by_cases ez : i=0
    · subst i
      change 0=masses n 0*(vSource x k).eval 0-w n 0*(primitive (P x*X^(k:ℕ))).eval 0+
        vν x k*w n 0*(hclock x.z).eval 0
      simp [mass_zero,primitive_at_zero,hclock_eval]
    let j : Fin 4 := ⟨i.val-1,by omega⟩
    have iv : i.val≠0 := fun z => ez (Fin.ext z)
    have ei : ord 4 (by decide) j=i := Fin.ext (by change i.val-1+1=i.val; omega)
    rw [←ei,target_at_ordinary n d cond]
  · have f : base n d live 11=β n d live • hmass n d live+unit 11 (legX x/2) := by
      rw [base,skeleton_dirty_zero n d live]
      simp [fixed]
    rw [f,dot_add,dot_unit]
    have b : dot (β n d live • hmass n d live) (power (Vvec n) (xs n) (k:ℕ))=0 := by
      calc
        _ = β n d live*dot (hmass n d live) (power (Vvec n) (xs n) (k:ℕ)) := by
          simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
        _ = _ := by rw [dirty_dot n d live k,mul_zero]
    rw [b]
    simp [vTarget,mass_dirty,w_dirty,power,V_at_dirty]

private theorem scaledFirst (g q r b c l a : ℝ) (hg : g≠0) (z : g*q+a=g*b)
    (s : ∀ α, α+q=b → α*r+q=r*b-c ∧ α*r^2+q=l) :
    g*q+a*r=g*(r*b-c) ∧ g*q+a*r^2=g*l := by
  have h : g*(a/g)=a := by rw [mul_comm,div_mul_cancel₀ _ hg]
  have f : a/g+q=b := by
    apply (mul_left_cancel₀ hg : _)
    rw [mul_add,h,add_comm,z]
  obtain ⟨e1,e2⟩ := s (a/g) f
  have f1 := congrArg (fun v : ℝ => g*v) e1
  have f2 := congrArg (fun v : ℝ => g*v) e2
  simp only [mul_add,←mul_assoc,h] at f1 f2
  exact ⟨by linarith only [f1],by linarith only [f2]⟩

private theorem scaledSecond (g q r s b c l a a' : ℝ) (hg : g≠0)
    (z : g*q+a+a'=g*b) (o : g*q+a*r+a'*s=g*(s*b-c))
    (sur : ∀ α β, α+β+q=b → α*r+β*s+q=s*b-c → α*r^2+β*s^2+q=l) :
    g*q+a*r^2+a'*s^2=g*l := by
  have ca (u : ℝ) : g*(u/g)=u := by rw [mul_comm,div_mul_cancel₀ _ hg]
  have za : a/g+a'/g+q=b := by
    apply (mul_left_cancel₀ hg : _)
    simp only [mul_add,ca]
    linarith only [z]
  have oa : a/g*r+a'/g*s+q=s*b-c := by
    apply (mul_left_cancel₀ hg : _)
    simp only [mul_add,←mul_assoc,ca]
    linarith only [o]
  have e := congrArg (fun v : ℝ => g*v) (sur (a/g) (a'/g) za oa)
  simp only [mul_add,←mul_assoc,ca] at e
  linarith only [e]

theorem pairOld (i j : Fin 3) : i≠j → ¬samePair (old 3 (by decide) i) (old 3 (by decide) j) := by
  decide +kernel +revert

noncomputable def ghostChart {x : Contact.Inputs} (n : OrdinaryNodes x) (d : Contact.Sweep.Domain x)
    (live : MassLive n) (cond : (RootPrefix.PZA x.z x.a).eval x.p=0)
    (first : (RootPrefix.FZAP x.z x.a x.p).eval x.r=0) (mark : Contact.value x=0) : GhostChart where
  x := xs n
  V := Vvec n
  base := base n d live
  target := vTarget n
  oldV j := by
    let k : Fin 5 := ⟨j.val,j.isLt.trans (by decide : 3<5)⟩
    have e : old 3 (by decide) j=ghosts k := by apply Fin.ext; simp [k,j.isLt]
    rw [e,V_at_ghost]
    exact live.gLive k
  oldGap := by
    intro i j e
    by_contra h
    exact clocks_separate n d _ _ (pairOld i j h) e
  firstSurplus := by
    intro a h k
    let r := x.r
    let g := masses n 5
    let q := kappa x*(Ksource x).eval r
    have h0 : dot (base n d live 5) (power (Vvec n) (xs n) 0)=g*q :=
      base_short_read n d live cond 5 (by decide) (w_ghost n 0) 0
    have ht0 : vTarget n 5 0=g*(B x).eval r := target_at_ghost n 0 0
    change dot (base n d live 5) (power (Vvec n) (xs n) 0)+a=vTarget n 5 0 at h
    rw [h0,ht0] at h
    obtain ⟨e1,e2⟩ := scaledFirst g q r ((B x).eval r) ((Csource x).eval r) ((Lambda x).eval r) a
      (live.gLive 0) h (fun α => first_V_surplus x d first α)
    have hg (j : ℕ) : dot (base n d live 5) (power (Vvec n) (xs n) j)=g*q :=
      base_short_read n d live cond 5 (by decide) (w_ghost n 0) j
    have ht (k : Fin 3) : vTarget n 5 k=g*(vSource x k).eval r := target_at_ghost n 0 k
    rw [hg,ht]
    change g*q+a*r^(k:ℕ)=g*(vSource x k).eval r
    fin_cases k
    · simpa [vSource] using h
    · simpa [vSource] using e1
    · exact e2
  secondSurplus := by
    intro a b z o k
    let r := x.r
    let s := Contact.secondRootClock x
    let g := masses n 6
    let q := kappa x*(Ksource x).eval s
    have hg (j : ℕ) : dot (base n d live 6) (power (Vvec n) (xs n) j)=g*q :=
      base_short_read n d live cond 6 (by decide) (w_ghost n 1) j
    have ht0 : vTarget n 6 0=g*(B x).eval s := target_at_ghost n 1 0
    have ht1 : vTarget n 6 1=g*(s*(B x).eval s-(Csource x).eval s) := by
      have h := target_at_ghost n 1 1
      change vTarget n 6 1=g*(X*B x-Csource x).eval s at h
      simpa using h
    change dot (base n d live 6) (power (Vvec n) (xs n) 0)+a+b=vTarget n 6 0 at z
    change dot (base n d live 6) (power (Vvec n) (xs n) 1)+a*r+b*s=vTarget n 6 1 at o
    rw [hg,ht0] at z
    rw [hg,ht1] at o
    have e := scaledSecond g q r s ((B x).eval s) ((Csource x).eval s) ((Lambda x).eval s) a b
      (live.gLive 1) z o (fun α β =>
        second_V_surplus x α β (n.second_surplus_exact d cond first mark))
    have ht (k : Fin 3) : vTarget n 6 k=g*(vSource x k).eval s := target_at_ghost n 1 k
    rw [hg,ht]
    change g*q+a*r^(k:ℕ)+b*s^(k:ℕ)=g*(vSource x k).eval s
    fin_cases k
    · simpa [vSource] using z
    · simpa [vSource] using o
    · exact e
  fixedRead i hs k := fixed_read_actual n d live cond i hs k

end RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.fixed_read_actual
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.ghostChart
