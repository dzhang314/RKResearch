module

public import RKCert.ReviewedNative.SDIRK8UndetectedDonorPivots
public import RKCert.ReviewedNative.SDIRK8OrdinaryShallowScale
public import RKCert.ReviewedNative.SDIRK8ThirdHeightMean

@[expose] public section
namespace RKResearch.Certified.Graded.FrontRead
open CubicReads RearRead MidpointFour ShiftedWords GradedPathHeight GradedPathHeight.Profile
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g B : K}

/-- At an original nonzero first scale, the three dirty source/donor
sites have zero weights, but any true height-two stage is clean and
its actual shift satisfies one fixed cubic. -/
theorem blind_second_cubic {H : ℕ} (o : HasOrder 8 A b) (width : s+1≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g)
    (short : ∀ i,¬Steps (edgeMatrix A g) b (H+1) i) {out z u v k : Fin (s+1)}
    (live : b out≠0) (ng : gauss (nodes A out)≠0) (off : ∀ i,b i*D2 A i=0)
    (src : (forwardProfile short).Alone 0 z) (pair : (forwardProfile short).PairAt 1 u v)
    (dif : nodes A u≠nodes A v) (active : (forwardProfile short).active k)
    (level : (forwardProfile short).level k=2) (law : Scale A g B) (lb : B≠0) :
    let x:=shift A g k
    b z=0 ∧ b u=0 ∧ b v=0 ∧ D2 A k=0 ∧ x^3-6*g*x^2+3*g^2*x+4*g^3=0 := by
  let D:=forwardProfile short
  let N:=edgeMatrix A g
  let h:=shift A g
  let M:=hop A g
  have arr {n : ℕ} {j : Fin (s+1)} (eq : D.level j=n) : Arrives N n j:=by
    rw [←eq]
    exact incoming_attained H j
  have W:=D.front_window src pair active level
  have h0 : h z=0:=by change shift A g z=0;rw [←first_hop A g];exact W.at0 _
  have hu : h u≠0:=by
    change shift A g u≠0
    rw [shift_is_first_power]
    exact D.singleton_first_shift src pair.left.1 pair.left.2 (arr pair.left.2)
  have hv : h v≠0:=by
    change shift A g v≠0
    rw [shift_is_first_power]
    exact D.singleton_first_shift src pair.right.1 pair.right.2 (arr pair.right.2)
  have hdif : h u≠h v:=by
    intro e
    apply dif
    change nodes A u-g*1=nodes A v-g*1 at e
    linear_combination e
  obtain ⟨dz,du,dv⟩:=window_scale W nz law h0 hu hv
  have kill:=undetected_kills_two_hops W o width low nz hd live ng off h0 hu hv hdif
    (dz.trans_ne (pow_ne_zero _ nz)) (du.trans_ne lb) (dv.trans_ne lb)
  have read:=twin_reads W h0 hu hv hdif (D.front_pair_feeds pair active level (arr level)) (by norm_num)
    (recenter A g (physical_identities o width low g nz hd).2)
  have ck : D2 A k=0:=(mul_eq_zero.mp (show D2 A k*M h k=0 from congrFun kill k)).resolve_right read.1
  have early : M (M h) k=0:=by
    rw [W.fourth,W.at0,W.left,W.right,h0]
    ring
  exact ⟨(mul_eq_zero.mp (off z)).resolve_right (dz.trans_ne (pow_ne_zero _ nz)),
    (mul_eq_zero.mp (off u)).resolve_right (du.trans_ne lb),(mul_eq_zero.mp (off v)).resolve_right (dv.trans_ne lb),
    ck,shallow_clean_cubic o width low nz hd law lb ck early⟩

end RKResearch.Certified.Graded.FrontRead
