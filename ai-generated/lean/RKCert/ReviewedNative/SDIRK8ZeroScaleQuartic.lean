module

public import RKCert.ReviewedNative.SDIRK8TwinQuarticDetection
public import RKCert.ReviewedNative.SDIRK8OrdinaryShallowScale
public import RKCert.ReviewedNative.SDIRK8ThirdHeightMean
public import RKCert.ReviewedNative.GradedProducts

@[expose] public section
namespace RKResearch.Certified.Graded.FrontRead
open ShiftedWords CubicReads RearRead GradedPathHeight GradedPathHeight.Profile
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s H : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

omit [CharZero K] in
theorem clean_of_zero_scale (law : Scale A g 0) (nz : g≠0) {i : Fin (s+1)} (shifted : shift A g i≠0) :
    D2 A i=0 := by
  have e:=law i
  rw [zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero 2 nz) shifted)

omit [CharZero K] in
theorem true_twin_opening (short : ∀ j,¬Steps (edgeMatrix A g) b (H+1) j) {z u v k : Fin (s+1)}
    (src : (forwardProfile short).Alone 0 z) (one : (forwardProfile short).PairAt 1 u v)
    (dif : nodes A u≠nodes A v) (act : (forwardProfile short).active k)
    (level : (forwardProfile short).level k=2) :
    shift A g z=0 ∧ shift A g u≠0 ∧ shift A g v≠0 ∧ shift A g u≠shift A g v ∧
      (edgeMatrix A g k u≠0 ∨ edgeMatrix A g k v≠0) := by
  let D:=forwardProfile short
  have arr {n : ℕ} {i : Fin (s+1)} (hi : D.level i=n) : Arrives (edgeMatrix A g) n i:=by
    rw [←hi];exact incoming_attained H i
  have W:=D.front_window src one act level
  have h0 : shift A g z=0:=by rw [←first_hop];exact W.at0 _
  have hu : shift A g u≠0:=by
    rw [shift_is_first_power];exact D.singleton_first_shift src one.left.1 one.left.2 (arr one.left.2)
  have hv : shift A g v≠0:=by
    rw [shift_is_first_power];exact D.singleton_first_shift src one.right.1 one.right.2 (arr one.right.2)
  have d : shift A g u≠shift A g v:=by
    intro e
    apply dif
    change nodes A u-g*1=nodes A v-g*1 at e
    linear_combination e
  exact ⟨h0,hu,hv,d,D.front_pair_feeds one act level (arr level)⟩

/-- A single nonzero-shift true height-two receiver suffices to force
the normalized quadratic to be idempotent at every site. No rear data
or output support are required. -/
theorem zero_scale_idempotent (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (law : Scale A g 0) (short : ∀ j,¬Steps (edgeMatrix A g) b (H+1) j)
    {z u v k : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (one : (forwardProfile short).PairAt 1 u v) (dif : nodes A u≠nodes A v)
    (act : (forwardProfile short).active k) (level : (forwardProfile short).level k=2)
    (nonzero : shift A g k≠0) : ∀ i,D2 A i=0 ∨ D2 A i=g^2 := by
  let d:=D2 A
  let W:=(forwardProfile short).front_window src one act level
  obtain ⟨h0,hu,hv,dt,feed⟩:=true_twin_opening short src one dif act level
  obtain ⟨dz,du,dv⟩:=window_scale W nz law h0 hu hv
  have dk:=clean_of_zero_scale law nz nonzero
  have paid : d∈zeroSpace A 2:=monomialStageDefect_mem A 1
  have part : d*d-g^2 • d∈zeroSpace A 4:=(zeroSpace A 4).sub_mem (zeroSpace_mul paid paid)
    ((zeroSpace A 4).smul_mem _ (zeroSpace_mono A (by decide : 2≤4) paid))
  have f:=twin_quartic_detect W o w low nz hd h0 hu hv dt feed part
  have zeros : ∀ j,(d*d-g^2 • d) (twinSites z u v k j)=0:=by
    have each (i : Fin (s+1)) (x : D2 A i=0 ∨ D2 A i=g^2) : (d*d-g^2 • d) i=0:=by
      change D2 A i*D2 A i-g^2*D2 A i=0
      rcases x with h|h <;> rw [h] <;> ring
    intro j
    fin_cases j
    · exact each z (Or.inr dz)
    · exact each u (Or.inl du)
    · exact each v (Or.inl dv)
    · exact each k (Or.inl dk)
  intro i
  have xi:=congrFun (f zeros) i
  change D2 A i*D2 A i-g^2*D2 A i=0 at xi
  have e : D2 A i*(D2 A i-g^2)=0:=by linear_combination xi
  exact (mul_eq_zero.mp e).imp id sub_eq_zero.mp

/-- Even when a true height-two clock equals the source clock, its
nonzero two-donor feed prevents the second idempotent value. -/
theorem zero_scale_second_clean (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (law : Scale A g 0) (short : ∀ j,¬Steps (edgeMatrix A g) b (H+1) j)
    {z u v k : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (one : (forwardProfile short).PairAt 1 u v) (dif : nodes A u≠nodes A v)
    (act : (forwardProfile short).active k) (level : (forwardProfile short).level k=2)
    (idp : D2 A k=0 ∨ D2 A k=g^2) : D2 A k=0 := by
  by_cases hs : shift A g k=0
  · refine idp.resolve_right ?_
    intro nd
    obtain ⟨h0,hu,hv,dt,feed⟩:=true_twin_opening short src one dif act level
    have W:=(forwardProfile short).front_window src one act level
    have nn:=twin_reads W h0 hu hv dt feed (by norm_num)
      (recenter A g (physical_identities o w low g nz hd).2)
    apply nn.1
    have ss:=shifted_defect A g k
    rw [nd,hs,mul_zero,add_zero] at ss
    change (edgeMatrix A g *ᵥ shift A g) k=0
    linear_combination (-1/2:K)*ss
  · exact clean_of_zero_scale law nz hs

end RKResearch.Certified.Graded.FrontRead
