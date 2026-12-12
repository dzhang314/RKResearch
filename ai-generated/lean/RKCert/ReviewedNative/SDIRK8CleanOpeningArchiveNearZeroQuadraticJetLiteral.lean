module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticLiteralFaceSimple
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Literal eighteen-ordinate jet of the first quadratic family.
Each row is the four ascending powers of z=a+b, with the exact
hex numerator and denominator from the independently checked
characteristic-zero receipt. The actual gate and incidence fits
are separate from this data and its constant read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open scoped BigOperators

def quadraticJetLimbData : Fin 18 → Fin 4 → ℤ × ℕ :=
  ![![(0xa2,0xd),(0x1ef,0xd),(0x0,0x1),(-0x2d,0xd)],
    ![(-0x5e17,0xa9),(-0x12fff,0xa9),(0x98d,0xa9),(0x1ec3,0xa9)],
    ![(0x17fca4e,0x895),(0x59f47b0,0x895),(-0xfd3dd6,0x895),(-0xd59168,0x895)],
    ![(-0x75b1d0107,0x6f91),(-0xe005de674,0x6f91),(-0xb27103cf,0x895),(-0x21836d96,0x895)],
    ![(0x4084f36d1cfc,0x5aa5d),(-0x975e492ea79c,0x5aa5d),(0x17ae088833394,0x5aa5d),(0x89c8bc476b5c,0x5aa5d)],
    ![(-0x148a18e016fdc24,0x49a6b9),(0x4eef3e0ad93819c,0x49a6b9),(-0xc9d3ce0ee00986c,0x49a6b9),(-0x48c8207126ab154,0x49a6b9)],
    ![(-0x9ca3d6b7ddbd495488,0x3bd7765),(0x4817b87b54a9ba0d3e8,0x3bd7765),(-0x70814117acf5473dda8,0x3bd7765),(-0x2b5afcff15d5c8444d8,0x3bd7765)],
    ![(0x2a5caf6da1dbf7e60ca98,0x309f1021),(-0x16a344e44e0cc4e0a7bc1c,0x309f1021),(0x271a67a070a860520a8d98,0x309f1021),(0xecce217d8d6aeefb759a4,0x309f1021)],
    ![(0x1b17103c27d98093eb3c0bcc0,0x27813d1ad),(-0xbda049d5738c5e32039fdd230,0x27813d1ad),(0x124e86b0c5948266f468c8c8c0,0x27813d1ad),(0x711f7b41d02137fd06398eb10,0x27813d1ad)],
    ![(-0x2a9d4d719d7f567d452b41f06af0,0x201901a5c9),(0x142a116bf207e4523d944df78d750,0x201901a5c9),(-0x21122442dc571827abf9f7f059dd0,0x201901a5c9),(-0xca238e28ea01f9c63da815b183f0,0x201901a5c9)],
    ![(-0x71d00efd537e96b04b505744195cc40,0x1a145156b35),(0x32539259a5b7d3c5215161aa4f688500,0x1a145156b35),(-0x4e527869ee63ef28f6b80a23ac5111c0,0x1a145156b35),(-0x1e34c29f14b03313b2a02cbcbfc39b00,0x1a145156b35)],
    ![(0x143d51010ed47d5d6f9f69096e14131b0,0x201901a5c9),(-0x632c92301ab83875974935e99bdc59c8410,0x1530821671b1),(0xa04126d634726967f35dddc4dd78d0cdb10,0x1530821671b1),(0x3d61e9a7753e9842920c5ea5d3f1b17a5b0,0x1530821671b1)],
    ![(0x13b2b093ea3541ecd4ff4b27a59a632e5f2b40,0x113769b23c5fd),(-0x8740706f1dbdcfa0cb2b03604b6614066dbe00,0x113769b23c5fd),(0xcd44976a3eb4bebb38b372ec18d6d25d2741c0,0x113769b23c5fd),(0x4f8996dcc0eb579e1c45cf1eb8a121d6606000,0x113769b23c5fd)],
    ![(-0x500449e095f7d47c1020671fe6a887b255b949480,0xdfd05e0d10dd9),(0x24fe5328aae642fd7aa58fbab71d8abcf770ff8e00,0xdfd05e0d10dd9),(-0x3b9fb6a9e1c970d05e64574e3d0e4bdb303e4ae180,0xdfd05e0d10dd9),(-0x16d92e4238e163905e2c0db0162f3044fb42a92600,0xdfd05e0d10dd9)],
    ![(-0x35f7e2f96101a1b41efb125dace3ff131404c2a8e000,0xb5d94c6a9db405),(0x165e040117f9409a05bfcac1e53f363ff04d039e4e680,0xb5d94c6a9db405),(-0x20e82e50f67806104595ffa92d96efd5700d92bc9fc00,0xb5d94c6a9db405),(-0xcd3b04864a6752303de500a7511f2f6cb3f5dbb45b80,0xb5d94c6a9db405)],
    ![(0x18d30ac32cf0c9dd76729065ef35f66020bbb603420a8d80,0x93c08e16a022441),(-0xb6a0f22dc9340863e3586103f4e3ca4c37a9b745f2e456a0,0x93c08e16a022441),(0x12521ec07ae48e5a3272ea3c8cc18d709ba659b20501ad480,0x93c08e16a022441),(0x706a2c3163142a4660785b5e51b1c5afeaa592fc839dbbe0,0x93c08e16a022441)],
    ![(-0xbb29721ecab6474bca8d9d2882a447630e83829879caf6800,0x780c7372621bd74d),(0x116155589776850eb66b2d69d0e04b4764de06a59d46a098980,0x780c7372621bd74d),(-0x2a94287516ae33b5615b76d23958ec65fa31ad1053a6775d800,0x780c7372621bd74d),(-0xf4ff5a5aead8a3255e477e2b902c662cafb0a43f032d624c80,0x780c7372621bd74d)],
    ![(-0x7bcfbde7db01dc76726fc71a9acd735fe3e2b7c5fbbecca23af280,0x618a1dccefb69eee9),(0x38dd29337fb4791d7315ebad2159f6560a9ad25527c0a1078110500,0x618a1dccefb69eee9),(-0x5b31039be049cc1d9091e6f71efe0c0d010a1d2ddc14e174f8d6f80,0x618a1dccefb69eee9),(-0x22fa17aabf54baad474bfc0b7dcacf3053e80314a91f19f55e50f00,0x618a1dccefb69eee9)]]

variable {R : Type*} [CommRing R]

noncomputable def quadraticJetLimb (f : ℚ→+*R) (i : Fin 18) (j : Fin 4) : R :=
  f (((quadraticJetLimbData i j).1:ℚ)/((quadraticJetLimbData i j).2:ℚ))

noncomputable def quadraticJetCoefficient (f : ℚ→+*R) (z : R) (i : Fin 18) : R :=
  quadraticJetLimb f i 0+quadraticJetLimb f i 1*z+
    quadraticJetLimb f i 2*z^2+quadraticJetLimb f i 3*z^3

noncomputable def quadraticLiteralJetOver (f : ℚ→+*R) (z : R) : R[X] :=
  C (quadraticJetCoefficient f z 0)+∑ i : Fin 17,
    C (quadraticJetCoefficient f z i.succ)*X^(i.val+1)

theorem quadratic_literal_jet_over_map {S : Type*} [CommRing S]
    (f : ℚ→+*R) (g : R→+*S) (z : R) :
    (quadraticLiteralJetOver f z).map g=quadraticLiteralJetOver (g.comp f) (g z) := by
  have c (i : Fin 18) : g (quadraticJetCoefficient f z i)=
      quadraticJetCoefficient (g.comp f) (g z) i := by
    simp only [quadraticJetCoefficient,quadraticJetLimb,map_add,map_mul,map_pow,RingHom.comp_apply]
  simp only [quadraticLiteralJetOver,Polynomial.map_add,Polynomial.map_C,Polynomial.map_sum,
    Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,c]

variable {K : Type*} [Field K] [CharZero K]

noncomputable def quadraticLiteralJet (a b : K) : K[X] :=
  quadraticLiteralJetOver (Rat.castHom K) (a+b)

theorem quadratic_literal_jet_coeff_zero (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (quadraticLiteralJet a b).coeff 0=quadraticSimpleOrdinate b := by
  have tail : (∑ i : Fin 17, (C (quadraticJetCoefficient (Rat.castHom K) (a+b) i.succ)*X^(i.val+1):K[X]).coeff 0)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C_mul_X_pow,if_neg (Nat.ne_of_lt (Nat.zero_lt_succ i.val))]
  rw [quadraticLiteralJet,quadraticLiteralJetOver,coeff_add,coeff_C_zero,finsetSum_coeff,tail,add_zero]
  have bc := (quadratic_coordinates_read a b ha hb).2
  change (Rat.castHom K) (162/13)+(Rat.castHom K) (495/13)*(a+b)+
      (Rat.castHom K) (0/1)*(a+b)^2+(Rat.castHom K) (-45/13)*(a+b)^3=(162+90*b)/13
  simp only [Rat.coe_castHom,Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one]
  linear_combination ((90:K)/13)*bc

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
