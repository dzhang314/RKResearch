module

public import RKCert.ReviewedNative.SDIRK8FourthLocalCubicImplication
public import RKCert.ReviewedNative.SDIRK8LegendreUncancelledFourth

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open DelayedRatio Opening Interpolation MidpointFour ShiftedWords CubicReads RearRead FrontRead GradedPathHeight
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Retain the actual common spatial quadratic and the same nonzero
signed-to-ordinary multiplier on all stages and both orientations. -/
structure Fit (F : Frame A b g) where
  lam : K
  co : K
  a : Fin 3→K
  live : lam≠0
  signed : ∀i,b i*D2 A i=lam*signedSecond A b i
  stage : ∀i,gauss (nodes A i)=normalizedDefect A g i*(polynomial a (nodes A i)+co*normalizedDefect A g i)
  front : ∀j,coefP false g (F.t/g) j=mass g (F.t/g)*a j+co*coefD false g (F.t/g) j
  rear : ∀j,coefP true g (F.u/g) j=lam*mass g (F.u/g)*a j+lam^2*co*coefD true g (F.u/g) j
  front_inputs : feed (F.t/g)≠0 ∧ Primitive.B (F.t/g)≠0
  rear_inputs : feed (F.u/g)≠0 ∧ Primitive.B (F.u/g)≠0

theorem has_fit (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (dirty : ∀i,monomialStageDefect A 1 i≠0) : Nonempty (Fit F) := by
  let u:=F.t/g
  let v:=F.u/g
  let e:=F.ends o lo ng hd
  obtain ⟨kf,sf⟩:=forward_defects F o lo ng hd e
  obtain ⟨kr,_,lam,hl,signed,sr⟩:=reverse_defects F o lo ng hd e (dirty _)
  obtain ⟨a,b,c,B,st⟩:=normalized_factor o F.width.le lo ng hd dirty
  let a' : Fin 3→K:=![a,b,c]
  have fs (j : Fin 3) : gauss (point false g (g*u) j)=(1*localDefect u j)*
      (polynomial a' (point false g (g*u) j)+B*(1*localDefect u j)) := by
    rw [←(original_clocks F o lo ng hd e j).1,←sf,one_mul];exact st _
  have rs (j : Fin 3) : gauss (point true g (g*v) j)=(lam*localDefect v j)*
      (polynomial a' (point true g (g*v) j)+B*(lam*localDefect v j)) := by
    rw [←(original_clocks F o lo ng hd e j).2,←sr];exact st _
  refine ⟨⟨lam,B,a',hl,signed,st,?_,common_quadratic true g v lam B a' kr rs,⟨kf,?_⟩,⟨kr,?_⟩⟩⟩
  · intro j
    simpa only [one_mul,one_pow] using common_quadratic false g u 1 B a' kf fs j
  · change localDefect u 1≠0
    rw [←sf];exact div_ne_zero (dirty _) (pow_ne_zero _ ng)
  · change localDefect v 1≠0
    intro zero
    have eq:=sr 1
    rw [zero,mul_zero] at eq
    exact div_ne_zero (dirty _) (pow_ne_zero _ ng) eq

omit [CharZero K] in
theorem poly_fit {a p d : Fin 3→K} {s t : K} (x : K)
    (fit : ∀j,p j=s*a j+t*d j) : polynomial p x=s*polynomial a x+t*polynomial d x := by
  unfold polynomial;rw [fit 0,fit 1,fit 2];ring

theorem calibrated_site (rev : Bool) {g v h z w T d a B lam : K} (r : Primitive.Reads g v h z w T)
    (ng : g≠0) (nv : v≠0) (hb : Primitive.B v≠0) (k : feed v≠0) (nw : w≠0) (nT : T≠0)
    (signed : w*d=lam*z)
    (stage : gauss (side rev (g*(1+h)))=(d/g^2)*(a+B*(d/g^2)))
    (fit : polynomial (coefP rev g v) (side rev (g*(1+h)))=lam*mass g v*a+
      lam^2*B*polynomial (coefD rev g v) (side rev (g*(1+h)))) :
    (k₀ g v).eval h+lam^2*B*(k₁ g v).eval h=0 := by
  obtain ⟨l,row,view⟩:=local_individual ng nw signed r.defect
  rw [gauss_side,view] at stage
  have pf : polynomial (coefP rev g v) (side rev (g*(1+h)))=polynomial (coefP false g v) (g*(1+h)):=
    own_quadratic rev g (g*v) (g*(1+h)) (Interpolation.samples g v)
  have df : polynomial (coefD rev g v) (side rev (g*(1+h)))=polynomial (coefD false g v) (g*(1+h)):=
    own_quadratic rev g (g*v) (g*(1+h)) (defectSamples v)
  rw [pf,df] at fit
  apply proper r ng nv hb k nw nT row
  exact local_quartic _ _ _ _ _ _ _ _ stage fit

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
