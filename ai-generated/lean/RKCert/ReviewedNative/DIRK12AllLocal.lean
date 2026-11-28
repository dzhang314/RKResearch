module

public import RKCert.ReviewedNative.LocalUnitPortfolio
public import RKCert.ReviewedNative.DIRK12RationalBooleSeventeenFlag
public import RKCert.ReviewedNative.DIRK12LateZeroSeventeenFlag
public import RKCert.ReviewedNative.DIRK12Local13And23Flag
public import RKCert.ReviewedNative.DIRK12Local17Flag

@[expose] public section

namespace RKResearch.Certified.DIRK12AllLocal
open RKResearch
open scoped Matrix

def d0 : Nat := 5039374016687003004211200
def d1 : Nat := 305807018854790483872181066130341843227387048188860965113227892651768838898370130289730196180785553599791721930486639649759737965925430833940328649622200000000000
def d2 : Nat := 9370597682740585664870472128513521805024601763765847131275451577780282936171139627713830966501762441675657438393146085806255980349931522781208396660030776780162451762053767709046154782185402992765744536290860028480180563138316441444003046011668765424145389885443810874123138069675479921225256196854297119977624974378753261407096911288559021164476109752607612373447680000
def d3 : Nat := 20211619183816414575976140204491158405887366600598101785912794152960000000

theorem denominator_gcd : (((d0.gcd d1).gcd d2).gcd d3) = 1032727449600 := by
  decide +kernel

theorem common_smooth : (((d0.gcd d1).gcd d2).gcd d3) ∣ (Nat.factorial 12)^3 := by
  rw [denominator_gcd]
  decide +kernel

theorem some_denominator_is_unit (R : Type*) [CommRing R] [IsLocalRing R]
    (hF : IsUnit (Nat.factorial 12 : R)) :
    IsUnit (d0 : R) ∨ IsUnit (d1 : R) ∨ IsUnit (d2 : R) ∨ IsUnit (d3 : R) := by
  have hg : IsUnit (((d0.gcd d1).gcd d2).gcd d3 : R) := isUnit_of_dvd_unit
    (Nat.cast_dvd_cast (α := R) common_smooth)
    (by simpa only [Nat.cast_pow] using hF.pow 3)
  rcases local_unit_of_gcd R ((d0.gcd d1).gcd d2) d3 hg with ha | hd
  · rcases local_unit_of_gcd R (d0.gcd d1) d2 ha with hb | hc
    · rcases local_unit_of_gcd R d0 d1 hb with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl hc))
  · exact Or.inr (Or.inr (Or.inr hd))

/-- Every local coefficient ring inverting 12! admits a width-17 ordinary
DIRK tableau of exact rooted order twelve. No Henselianity is used. -/
theorem exact17 (R : Type*) [CommRing R] [IsLocalRing R]
    (hF : IsUnit (Nat.factorial 12 : R)) :
    ∃ (U : Matrix (Fin 17) (Fin 17) R) (w : Fin 17 → R),
      U.IsLowerTriangular ∧ U 0 0 = 0 ∧ (24:R) * U 1 1 = 1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w := by
  rcases some_denominator_is_unit R hF with h0 | h1 | h2 | h3
  · apply DIRK12RationalBooleSeventeenFlag.exists_exact_localization
    rw [show DIRK12RationalBooleSeventeenFlag.D = (d0 : Int) by decide +kernel,
      Int.cast_natCast]
    exact h0
  · apply DIRK12LateZeroSeventeenFlag.exists_exact_localization
    rw [show DIRK12LateZeroSeventeenFlag.D = (d1 : Int) by decide +kernel,
      Int.cast_natCast]
    exact h1
  · apply DIRK12Local13And23Flag.exists_exact_localization
    rw [show DIRK12Local13And23Flag.D = (d2 : Int) by decide +kernel,
      Int.cast_natCast]
    exact h2
  · apply DIRK12Local17Flag.exists_exact_localization
    rw [show DIRK12Local17Flag.D = (d3 : Int) by decide +kernel,
      Int.cast_natCast]
    exact h3

end RKResearch.Certified.DIRK12AllLocal

#print axioms RKResearch.Certified.DIRK12AllLocal.exact17
