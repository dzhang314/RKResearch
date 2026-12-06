module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningActualCenterRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningQuadraticPlace

@[expose] public section

/-! Exact data of the three possible reciprocal-clock centers.
All lower mixed coefficients are the actual ones by the previously
checked literal transport. The tiny boundary reads now also have
their specified residues, not merely nonzero characteristic-zero
coefficients. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open IntegerPolyRootReplay.QuadraticAffine Polynomial

inductive InfinityChart
  | zero
  | one
  | half

namespace InfinityChart

def center : InfinityChart→ℤ
  | zero=>0
  | one=>1
  | half=>1

def scale : InfinityChart→ℤ
  | zero=>1
  | one=>1
  | half=>2

def degree : InfinityChart→ℕ
  | zero=>12
  | one=>3
  | half=>3

def boundary : InfinityChart→List Base
  | zero=>zeroBoundary
  | one=>oneBoundary
  | half=>halfBoundary

def residueBoundary : InfinityChart→List (ZMod 1031)
  | zero=>[233,961,464,215,177,629,636,351,922,450,843,317,912]
  | one=>[465,355,337,912]
  | half=>[663,181,634,952]

def pureInverse : InfinityChart→ZMod 1031
  | zero=>1005
  | one=>1005
  | half=>261

theorem degree_le (k : InfinityChart) : k.degree≤12 := by
  cases k <;> decide

theorem lower (k : InfinityChart) (r j : ℕ) (low : r+j<k.degree) :
    ((literalCenterPolynomial opening k.center k.scale).coeff r).coeff j=0 := by
  cases k
  · exact zero_literal_lower r j low
  · exact one_literal_lower r j low
  · exact half_literal_lower r j low

theorem boundary_read (k : InfinityChart) (j : ℕ) (bound : j≤k.degree) :
    ((literalCenterPolynomial opening k.center k.scale).coeff (k.degree-j)).coeff j=
      k.boundary.getD j 0 := by
  cases k
  · exact zero_literal_boundary j bound
  · exact one_literal_boundary j bound
  · exact half_literal_boundary j bound

private theorem residue_value (z : Base) :
    Sqrt2Section.residue z=(z.re:ZMod 1031)+(z.im:ZMod 1031)*558 := by
  simp only [Sqrt2Section.residue,Zsqrtd.lift_apply_apply,Sqrt2Section.residueRoot]

theorem boundary_residue_read (k : InfinityChart) :
    k.boundary.map Sqrt2Section.residue=k.residueBoundary := by
  have read : k.boundary.map Sqrt2Section.residue=
      k.boundary.map (fun z : Base=>(z.re:ZMod 1031)+(z.im:ZMod 1031)*558) :=
    List.map_congr_left (fun z _=>residue_value z)
  rw [read]
  cases k <;> decide

/-- The pure inner coefficient of the first nonzero mixed degree
has unit residue in the specified orientation. -/
theorem pure_unit (k : InfinityChart) :
    Sqrt2Section.residue (k.boundary.getD k.degree 0)*k.pureInverse=1 := by
  rw [residue_value]
  cases k <;> decide

end InfinityChart

variable {R : Type*} [CommRing R]

/-- Actual characteristic-zero mixed vanishings, transported into
the coefficient ring rather than inferred from a congruence. -/
theorem actual_chart_lower (f : Sqrt2Section.Base→+*R)
    (k : InfinityChart) (r j : ℕ) (low : r+j<k.degree) :
    ((archiveInfinityCenterPoly (f Sqrt2Section.firstOpening) k.center k.scale).coeff r).coeff j=0 := by
  have live : r≤42 := by
    have d:=InfinityChart.degree_le k
    omega
  have eq : Sqrt2Section.firstOpening=opening := rfl
  rw [eq,actual_center_mixed_transport f opening k.center k.scale r j live,
    InfinityChart.lower k r j low,map_zero]

theorem actual_chart_boundary (f : Sqrt2Section.Base→+*R)
    (k : InfinityChart) (j : ℕ) (bound : j≤k.degree) :
    ((archiveInfinityCenterPoly (f Sqrt2Section.firstOpening) k.center k.scale).coeff
      (k.degree-j)).coeff j=f (k.boundary.getD j 0) := by
  have live : k.degree-j≤42 := by
    have d:=InfinityChart.degree_le k
    omega
  have eq : Sqrt2Section.firstOpening=opening := rfl
  rw [eq,actual_center_mixed_transport f opening k.center k.scale (k.degree-j) j live,
    InfinityChart.boundary_read k j bound]

variable {K : Type*} [Field K]

/-- Convert the three residue alternatives into a single small
centered numerator Y=D*V-c in the same valuation subring. -/
theorem exists_small_chart (T : ValuationSubring K) (v : T)
    (h : IsLocalRing.residue T v=0 ∨ IsLocalRing.residue T v=1 ∨
      2*IsLocalRing.residue T v=1) :
    ∃ k : InfinityChart, IsLocalRing.residue T ((k.scale:T)*v-(k.center:T))=0 := by
  rcases h with z|o|h
  · refine ⟨.zero,?_⟩
    have a : ((InfinityChart.zero.scale:ℤ):T)=1 := by simp [InfinityChart.scale]
    have b : ((InfinityChart.zero.center:ℤ):T)=0 := by simp [InfinityChart.center]
    rw [a,b,one_mul,sub_zero]
    exact z
  · refine ⟨.one,?_⟩
    have a : ((InfinityChart.one.scale:ℤ):T)=1 := by simp [InfinityChart.scale]
    have b : ((InfinityChart.one.center:ℤ):T)=1 := by simp [InfinityChart.center]
    rw [a,b,one_mul,map_sub,o,map_one,sub_self]
  · refine ⟨.half,?_⟩
    have a : ((InfinityChart.half.scale:ℤ):T)=2 := by simp [InfinityChart.scale]
    have b : ((InfinityChart.half.center:ℤ):T)=1 := by simp [InfinityChart.center]
    rw [a,b,map_sub,map_mul,map_ofNat,h,map_one,sub_self]

/-- The actual pure inner coefficient is a residue unit in every
extension of the chosen coefficient place. -/
theorem actual_chart_pure_nonzero (T : ValuationSubring K)
    (f : Sqrt2Section.Base→+*T) (j : ZMod 1031→+*IsLocalRing.ResidueField T)
    (reduce : (IsLocalRing.residue T).comp f=j.comp Sqrt2Section.residue)
    (k : InfinityChart) :
    IsLocalRing.residue T (((archiveInfinityCenterPoly
      (f Sqrt2Section.firstOpening) k.center k.scale).coeff 0).coeff k.degree)≠0 := by
  have e:=actual_chart_boundary f k k.degree le_rfl
  rw [Nat.sub_self] at e
  rw [e]
  have red : IsLocalRing.residue T (f (k.boundary.getD k.degree 0))=
      j (Sqrt2Section.residue (k.boundary.getD k.degree 0)) := by
    change ((IsLocalRing.residue T).comp f) (k.boundary.getD k.degree 0)=_
    rw [reduce,RingHom.comp_apply]
  have unit:=congrArg j (InfinityChart.pure_unit k)
  rw [map_mul,map_one,←red] at unit
  intro van
  rw [van,zero_mul] at unit
  exact zero_ne_one unit

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
