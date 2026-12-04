module

public import RKCert.ReviewedNative.SDIRK8LegendreCofactorPencil
public import RKCert.ReviewedNative.SDIRK8LegendreForwardDefects
public import RKCert.ReviewedNative.SDIRK8LegendreSignedDefects

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre
open GradedPathHeight ShiftedWords CubicReads RearRead FrontRead DelayedRatio Opening Interpolation MidpointFour
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def rawCofactor (g u v : K) : K :=
  let row:=Pencil.row (coefP false g u) (coefD false g u) (coefP true g v) (coefD true g v)
  Pencil.raw (mass g u) (mass g v) (row 0) (row 1) (row 2)

def guard (v : K) := v^8*(beta v)^6*(feed v)^2*(cubic v)^2

omit [CharZero K] in
theorem guard_ne {v : K} (hv : v≠0) (k : feed v≠0)
    (s1 : localDefect v 1≠0) (s2 : localDefect v 2≠0) : guard v≠0 := by
  have hb : beta v≠0:=s1
  have hj : cubic v≠0:=by
    intro bad
    apply s2
    change (-beta v*cubic v)/feed v=0
    rw [bad,mul_zero,zero_div]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hv)
    (pow_ne_zero _ hb)) (pow_ne_zero _ k)) (pow_ne_zero _ hj)

/-- A characteristic-zero statement for the all-dirty nine-edge chart.
The raw Legendre cofactor holds whether the two ratios are different or equal.
Its primitive unequal-ratio factor is a further assertion. -/
theorem original_raw (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (dirty : ∀i,monomialStageDefect A 1 i≠0) :
    rawCofactor g (F.t/g) (F.u/g)=0 ∧ guard (F.t/g)≠0 ∧ guard (F.u/g)≠0 := by
  let u:=F.t/g
  let v:=F.u/g
  let e:=F.ends o lo ng hd
  obtain ⟨kf,sf⟩:=forward_defects F o lo ng hd e
  obtain ⟨kr,_,lam,_,_,sr⟩:=reverse_defects F o lo ng hd e (dirty _)
  have df (j : Fin 3) : localDefect u j≠0 := by
    rw [←sf]
    exact div_ne_zero (dirty _) (pow_ne_zero _ ng)
  have dr (j : Fin 3) : localDefect v j≠0 := by
    intro z
    have eq:=sr j
    rw [z,mul_zero] at eq
    exact div_ne_zero (dirty _) (pow_ne_zero _ ng) eq
  have un : u≠0:=div_ne_zero e.live_front ng
  have vn : v≠0:=div_ne_zero e.live_rear ng
  refine ⟨?_,guard_ne un kf (df 1) (df 2),guard_ne vn kr (dr 1) (dr 2)⟩
  obtain ⟨a,b,c,B,all⟩:=normalized_factor o F.width.le lo ng hd dirty
  let coeff : Fin 3→K:=![a,b,c]
  have front (j : Fin 3) : gauss (point false g (g*u) j)=(1*localDefect u j)*
      (polynomial coeff (point false g (g*u) j)+B*(1*localDefect u j)) := by
    rw [←(original_clocks F o lo ng hd e j).1,←sf,one_mul]
    exact all _
  have rear (j : Fin 3) : gauss (point true g (g*v) j)=(lam*localDefect v j)*
      (polynomial coeff (point true g (g*v) j)+B*(lam*localDefect v j)) := by
    rw [←(original_clocks F o lo ng hd e j).2,←sr]
    exact all _
  apply Pencil.raw_zero (local_mass_ne ng un kf (df 1) (df 2)) (local_mass_ne ng vn kr (dr 1) (dr 2))
    B lam coeff
  · intro i
    simpa only [one_mul,one_pow] using common_quadratic false g u 1 B coeff kf front i
  · exact common_quadratic true g v lam B coeff kr rear

/-- The same physical result phrased without a supplied ten-stage frame. -/
theorem nine_edge_raw (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) :
    ∃ F : Frame A b g,rawCofactor g (F.t/g) (F.u/g)=0 ∧ guard (F.t/g)≠0 ∧ guard (F.u/g)≠0 := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  exact ⟨F,original_raw F o lo ng hd dirty⟩

end RKResearch.Certified.Graded.DepthNine.Legendre
