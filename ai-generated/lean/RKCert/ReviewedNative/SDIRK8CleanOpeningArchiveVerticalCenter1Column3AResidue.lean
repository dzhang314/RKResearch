module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Column3ASymbolic
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1H1Factor
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RawR2

@[expose] public section

/-! A single actual center-one normalized coordinate over the
oriented prime. This normal form is already shorter than the
canonical degree-33 complement, so its quotient is zero. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open ArchiveQ0.ExteriorPencil.NormalizedColumns NormalizedTable
open VerticalCenter2Coefficients (prime_int_zero)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneC3AResidue : ZP := [0, 0, 424, 124, 4, 308, 313, 639, 474]
private def c3aCarry : ZP := [0, 0, -209115640987342616, 7541662466558856028, -109550198050919485148, 807331620478109433812, -3184568565904267088063, 6380558189881209184311, -5326666437488763223254]

private theorem c3a_packed :
    equalCheck 154742504910672534362390528 (centerOneC3AExpr 559)
      (.plus (.atom centerOneC3AResidue) (.coeff 1031 (.atom c3aCarry)))=true := by
  decide

theorem center_one_c3_a_residue_short :
    centerOneC3AResidue.length<VerticalCenter1Record.monicComplement.length := by
  decide

/-- The actual scalar is equal to its residue polynomial even
before assuming a root of the recorded complement. -/
theorem actual_center_one_c3_a_residue {S : Type*} [CommRing S]
    (f : PointField→+*S) (g : S) :
    (normalized g (559:S) (1:S) (3:Fin 4)).a=eval centerOneC3AResidue g := by
  have h : (normalized g (559:S) (1:S) (3:Fin 4)).a=
      Packing.read g (centerOneC3AExpr 559) := by
    simpa only [Int.cast_ofNat] using actual_center_one_c3_a_read g (559:ℤ)
  exact h.trans (by
    simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g c3a_packed)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
