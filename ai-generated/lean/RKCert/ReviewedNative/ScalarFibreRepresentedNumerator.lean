module

public import RKCert.ReviewedNative.ScalarFibrePackedProduct

@[expose] public section

/-! Identify a physical polynomial expression with a protected literal numerator in the
entire reduced algebra, up to a multiplier. No reduction of the physical field is assumed. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Packing.ReducedNumerator
open Polynomial
local notation "val" => RKResearch.Certified.IntegerPolyRootReplay.eval

theorem map_expr {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (p : Expr) :
    f (read x p) = read (f x) p := by
  induction p with
  | atom q => exact DenseUnit.hom_horner f q x
  | plus a b ha hb => simp only [read,map_add,ha,hb]
  | minus a b ha hb => simp only [read,map_sub,ha,hb]
  | times a b ha hb => simp only [read,map_mul,ha,hb]
  | coeff z a ha => simp only [read,map_mul,map_intCast,ha]

def modExpr (p : ℤ) : Expr → Expr
  | .atom a => .atom (a.map (· % p))
  | .plus a b => .plus (modExpr p a) (modExpr p b)
  | .minus a b => .minus (modExpr p a) (modExpr p b)
  | .times a b => .times (modExpr p a) (modExpr p b)
  | .coeff z a => .coeff (z%p) (modExpr p a)

theorem cast_mod {Y : Type*} [CommRing Y] (p z : ℤ) (char : (p:Y)=0) : ((z%p:ℤ):Y)=(z:Y) := by
  have e := congrArg (Int.castRingHom Y) (Int.emod_add_mul_ediv z p)
  simpa only [map_add,map_mul,Int.coe_castRingHom,char,zero_mul,add_zero] using e

theorem val_mod {Y : Type*} [CommRing Y] (p : ℤ) (char : (p:Y)=0) (g : Y) (z : ZP) :
    val (z.map (· % p)) g = val z g := by
  induction z with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,IntegerPolyRootReplay.eval,cast_mod p a char,ih]

theorem read_mod {Y : Type*} [CommRing Y] (p : ℤ) (char : (p:Y)=0) (g : Y) (e : Expr) :
    read g (modExpr p e) = read g e := by
  induction e with
  | atom a => exact val_mod p char g a
  | plus a b ha hb => simp only [modExpr,read,ha,hb]
  | minus a b ha hb => simp only [modExpr,read,ha,hb]
  | times a b ha hb => simp only [modExpr,read,ha,hb]
  | coeff z a ha => simp only [modExpr,read,ha,cast_mod p z char]

/-- The certificate is a characteristic-zero integer identity, evaluated in characteristic p
only after checking it. The small residue representative target is not equated in char. zero. -/
def certified (p : ℤ) (D target M A J : ZP) (e : Expr) (base : ℕ) : Bool :=
  equalCheck base (.plus (.times (modExpr p (.atom D)) (.atom A)) (.times (modExpr p e) (.atom M)))
    (.plus (.atom target) (.coeff p (.atom J)))

theorem link {Y : Type*} [CommRing Y] (p : ℤ) (D target M A J : ZP) (e : Expr) {base : ℕ}
    (checked : certified p D target M A J e base = true) (g : Y) (char : (p:Y)=0) (root : val D g=0) :
    read g e * val M g = val target g := by
  have v := eq_of_packed g (show equalCheck _ _ _ = true from checked)
  change read g (modExpr p (.atom D))*val A g + read g (modExpr p e)*val M g =
    val target g + (p:Y)*val J g at v
  rw [read_mod p char,read_mod p char,read,root,zero_mul,zero_add,char,zero_mul,add_zero] at v
  exact v

theorem physical_ne_zero {S K : Type*} [CommRing S] [IsDomain S] [Field K] [CharZero K]
    (p : ℤ) (D target M A J low : ZP) (a : ℤ) (e : Expr) {base : ℕ}
    (repr : D=low++[a]) (pos : low.length ≠ 0) (top : (a:S) ≠ 0) (char : (p:S)=0)
    (cert : certified p D target M A J e base = true)
    (protectedTarget : IsUnit (val target (AdjoinRoot.root (val D (X:S[X])))))
    (g : K) (root : val D g=0) : read g e ≠ 0 := by
  let ρ := Int.castRingHom S
  let ι := Int.castRingHom K
  let F := val D (X:S[X])
  have ht := DenseUnit.horner_top low a (fun e => top (by rw [e,Int.cast_zero]))
  rw [← repr] at ht
  have hp : (p:AdjoinRoot F)=0 := by simpa only [map_intCast,map_zero] using congrArg (AdjoinRoot.of F) char
  have hz : val D (AdjoinRoot.root F)=0 := by
    change val D ((AdjoinRoot.mk F) X)=0
    rw [← DenseUnit.hom_horner]; exact AdjoinRoot.mk_self
  have e0 := link p D target M A J e cert (AdjoinRoot.root F) hp hz
  have unit : IsUnit (read (AdjoinRoot.root F) e) := isUnit_of_dvd_unit ⟨_,e0.symm⟩ protectedTarget
  have hd : (val D (X:ℤ[X])).map ρ=F := by
    change (mapRingHom ρ) (val D X) = F
    rw [DenseUnit.hom_horner]; simp [F]
  have ed : (val D (X:ℤ[X])).eval₂ ι g = val D g := by
    change (eval₂RingHom ι g) (val D X)=_
    rw [DenseUnit.hom_horner]; simp
  have ew : (read (X:ℤ[X]) e).eval₂ ι g = read g e := by
    change (eval₂RingHom ι g) (read X e)=_
    rw [map_expr]; simp
  have mw : (read (X:ℤ[X]) e).map ρ = read (X:S[X]) e := by
    change (mapRingHom ρ) (read X e)=_
    rw [map_expr]; simp
  rw [← ew]
  apply Graded.ScalarFibreReduction.eval_ne_zero_of_isUnit_mk ρ ι Int.cast_injective
    _ _ (ht.1.trans_ne pos) (by rw [ht.2]; exact top) g (ed.trans root)
  rw [hd,mw,map_expr]
  exact unit

end RKResearch.Certified.IntegerPolyRootReplay.Packing.ReducedNumerator
