module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassWeights

@[expose] public section

/-! Field transport of already supplied right dot fits. The same paid power input is used on both sides; no concrete dot is decided. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open IntegerPolyRootReplay (ZP)
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil)

theorem actual_quadratic_W0_I3_right_mass_dot_fit_of_windows {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (nw ww : Fin 6→Fin 2→ZP) (N Wt : QuadraticTimeTapes)
    (nwfit : ∀ i, QuadraticI3RightMassWeightTapeFit true nw i)
    (wwfit : ∀ i, QuadraticI3RightMassWeightTapeFit false ww i)
    (nfit : ∀ j : Fin 4, quadraticI3LeftDotWindowFit 16 quadraticI3RightSharedPairCode (quadraticW0Den : ℤ)
      quadraticW0I3LeftMassPowerTape nw N j)
    (wfit : ∀ j : Fin 4, quadraticI3LeftDotWindowFit 16 quadraticI3RightSharedPairCode (quadraticW0Den : ℤ)
      quadraticW0I3LeftMassPowerTape ww Wt j) :
    QuadraticW0I3RightMassDotFit a b N Wt := by
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let f:=m.comp (C:K→+*K[X])
  have rel : z^4=10*z^2-1 := quadratic_W0_I3_left_mass_jet_quartic a b ha hb
  have nil : t^16=0 := i38_jet_mk_nil (K:=K) 15
  have den : ((quadraticW0Den : ℤ) : I38JetQuotient K 15)=m (C (quadraticW0Den:K)) := by
    rw [Int.cast_natCast]
    change (quadraticW0Den : I38JetQuotient K 15)=f (quadraticW0Den:K)
    exact (map_natCast f quadraticW0Den).symm
  have hn : QuadraticI3RightWeightFit t z nw
      (quadraticI3FrontMassBank t (quadraticI3RightRearKernel true t u)) :=
    actual_quadratic_W0_I3_right_mass_weights_of_lists a b ha hb true nw nwfit
  have hw : QuadraticI3RightWeightFit t z ww
      (quadraticI3FrontMassBank t (quadraticI3RightRearKernel false t u)) :=
    actual_quadratic_W0_I3_right_mass_weights_of_lists a b ha hb false ww wwfit
  have eN:=quadratic_I3_right_front_prefix_read t z 16 (quadraticW0Den : ℤ)
    quadraticW0I3LeftMassPowerTape nw N _ nil rel hn nfit
  have eW:=quadratic_I3_right_front_prefix_read t z 16 (quadraticW0Den : ℤ)
    quadraticW0I3LeftMassPowerTape ww Wt _ nil rel hw wfit
  rw [den] at eN eW
  exact ⟨eN,eW⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
