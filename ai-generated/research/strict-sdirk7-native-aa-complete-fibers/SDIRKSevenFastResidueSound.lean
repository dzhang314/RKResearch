module
public import SDIRKSevenFastResidueProgram
public import SDIRKSevenPackedConvolutionSound
public import SDIRKSevenAASpectral101PackedCoeff

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.PackedConvolution
open RKResearch.FiniteFreeResidueLift
open TowerVector (ure ure_cons fill read_fill)
open Polynomial
open scoped BigOperators

noncomputable section
local instance : Arithmetic Nat := mod101Scalar
set_option linter.style.haveILetI false

theorem natPoly_eval₂_ure {R : Type*} [CommRing R] (x : R) (a : List Nat) :
    (natPoly a).eval₂ (Nat.castRingHom R) x=ure (fun n:Nat=>(n:R)) x a := by
  induction a with
  | nil => simp [natPoly,ure]
  | cons a l ih => simp [natPoly,ure,ih]

/-- Both sides of the packed convolution are genuine quotient
polynomial products, not numerical evaluations of modulo-101 polynomials
at bases that could silently carry. -/
theorem packedMod101_read {R : Type*} [CommRing R] (φ : Mod101→+*R)
    (x : R) (a b : List Nat) (ok : packedProdCheck a b=true) :
    ure (fun n:Nat=>(n:R)) x (packedMod101 a b)=
      ure (fun n:Nat=>(n:R)) x a * ure (fun n:Nat=>(n:R)) x b := by
  rw [packedMod101,packedProd_exact a b ok,ure_map_comp]
  simp only [mod101_nat_cast φ]
  rw [TowerVector.ure_ofFn,←natPoly_eval₂_ure x a,←natPoly_eval₂_ure x b,←eval₂_mul]
  by_cases az : a=[]
  · subst a
    simp [natPoly]
  by_cases bz : b=[]
  · subst b
    simp [natPoly]
  have dn : (natPoly a*natPoly b).natDegree<a.length+b.length :=
    lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add (natPoly_degree az) (natPoly_degree bz))
  rw [eval₂_eq_sum_range' (Nat.castRingHom R) dn]
  exact Fin.sum_univ_eq_sum_range
    (fun i:Nat=>((natPoly a*natPoly b).coeff i:R)*x^i) (a.length+b.length)

theorem packedMod101Balanced_read {R : Type*} [CommRing R] (φ : Mod101→+*R)
    (x : R) (a b : List Nat) (ok : packedProdCheck a b=true) :
    ure (fun n:Nat=>(n:R)) x (packedMod101Balanced a b)=
      ure (fun n:Nat=>(n:R)) x a*ure (fun n:Nat=>(n:R)) x b := by
  rw [packedMod101Balanced_eq]
  exact packedMod101_read φ x a b ok

theorem res101_polyList_root (a : Spectral101Entry) (shape : a.low.length=a.width) :
    ure (fun n:Nat=>(n:Res101 a)) (root101 a) (res101PolyList a)=0 := by
  have eq := res101Modulus_eq_packed a shape
  rw [packed_ure_eq_polyList] at eq
  let φ := algebraMap Mod101 (Res101 a)
  have zr : (polyList ((res101PolyList a).map (fun n:Nat=>(n:Mod101)))).eval₂ φ (root101 a)=0 := by
    rw [eq,MonicQuotient.eval₂_root,MonicQuotient.mk_self]
  rw [polyList_eval,ure_map_comp] at zr
  simpa only [map_natCast] using zr

theorem ure_of_each_zero {R : Type*} [CommRing R] (x : R) (l : List Nat)
    (z : l.all (·==0)=true) : ure (fun n:Nat=>(n:R)) x l=0 := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at z
    rw [ure_cons,beq_iff_eq.mp z.1,Nat.cast_zero,ih z.2,mul_zero,zero_add]

/-- A successful experimental input quotient can only return the
correct product; no reciprocal series property is used. -/
theorem tryFastRes101Mul_sound (a : Spectral101Entry) (iv : List Nat) (x y z : Spectral101V a)
    (ok : tryFastRes101Mul a iv x y=some z) :
    res101ReadVal a z=res101ReadVal a x*res101ReadVal a y := by
  letI : Arithmetic (Res101 a) := ringArith (Res101 a)
  let p := res101PolyList a
  let l := fill x
  let r := fill y
  let raw := packedMod101Balanced l r
  let q := proposedRevQuot a.width raw iv
  let c := fastDifference raw p q
  change (if a.low.length=a.width ∧ packedProdCheck l r=true then
    if packedProdCheck p q then
      if (c.drop a.width).all (·==0) then some (res101Vec a c) else none
    else none else none)=some z at ok
  split at ok
  · rename_i fst
    split at ok
    · rename_i sec
      split at ok
      · rename_i allz
        obtain rfl := Option.some.inj ok
        let φ := algebraMap Mod101 (Res101 a)
        let e := mod101ScalarMap φ
        let s := root101 a
        have rawq := packedMod101Balanced_read φ s l r fst.2
        have pq := packedMod101Balanced_read φ s p q sec
        rw [res101_polyList_root a fst.1,zero_mul] at pq
        have rawC : ure (fun n:Nat=>(n:Res101 a)) s c=
            ure (fun n:Nat=>(n:Res101 a)) s raw := by
          change ure e.f s (addCoeffs raw ((packedMod101Balanced p q).map (fun n : Nat=>-n)))=_
          rw [TowerVector.ure_add e s,TowerVector.ure_neg e s]
          change ure (fun n:Nat=>(n:Res101 a)) s raw+
            -ure (fun n:Nat=>(n:Res101 a)) s (packedMod101Balanced p q)=_
          rw [pq,neg_zero,add_zero]
        have trunc : ure (fun n:Nat=>(n:Res101 a)) s c=
            ure (fun n:Nat=>(n:Res101 a)) s (c.take a.width) := by
          conv_lhs => rw [←List.take_append_drop a.width c]
          rw [ure_append,ure_of_each_zero s _ allz,mul_zero,add_zero]
        change ure (fun n:Nat=>(n:Res101 a)) s (c.take a.width)=_
        rw [←trunc,rawC,rawq]
        have nz : ((numR 0:Nat):Res101 a)=0 := by
          change ((0:Nat):Res101 a)=0
          exact Nat.cast_zero
        rw [show l=fill x from rfl,show r=fill y from rfl,read_fill _ nz,read_fill _ nz]
        rfl
      · cases ok
    · cases ok
  · cases ok

theorem fastRes101Mul_sound (a : Spectral101Entry) (iv : List Nat) (x y : Spectral101V a) :
    res101ReadVal a (fastRes101Mul a iv x y)=res101ReadVal a x*res101ReadVal a y := by
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (Res101 a) := ringArith (Res101 a)
  unfold fastRes101Mul
  split
  · exact (res101Read a).mul x y
  · split
    · exact ((res101Read a).mul y x).trans (mul_comm _ _)
    · split
      · rename_i e
        have z := res101Zeros_sound a (res101Vec a []) (by rfl)
        rw [z]
        simp only [Bool.or_eq_true] at e
        rcases e with e|e
        · rw [res101Zeros_sound a x e,zero_mul]
        · rw [res101Zeros_sound a y e,mul_zero]
      · split
        · rename_i t ht
          exact tryFastRes101Mul_sound a iv x y t ht
        · exact (res101Read a).mul x y

/-- Identical residue algebra, with a separately checked fast candidate
in every base multiplication and exact fallback where the check fails. -/
def fastRes101Read (a : Spectral101Entry) (iv : List Nat) :
    @ProgramMap (Spectral101V a) (Res101 a) (fastRes101Ops a iv) (ringArith (Res101 a)) := by
  letI : Arithmetic (Spectral101V a) := fastRes101Ops a iv
  letI : Arithmetic (Res101 a) := ringArith (Res101 a)
  let old : @ProgramMap (Spectral101V a) (Res101 a) (res101Ops a) (ringArith (Res101 a)) := res101Read a
  refine ⟨res101ReadVal a,?_,?_,fastRes101Mul_sound a iv,?_,?_⟩
  · exact @ProgramMap.int _ _ (res101Ops a) (ringArith (Res101 a)) old
  · exact @ProgramMap.add _ _ (res101Ops a) (ringArith (Res101 a)) old
  · exact @ProgramMap.neg _ _ (res101Ops a) (ringArith (Res101 a)) old
  · exact @ProgramMap.inv _ _ (res101Ops a) (ringArith (Res101 a)) old

#print axioms packedMod101_read
#print axioms fastRes101Read

end
end RKResearch.Certified.MixedResidue.AAFour
end
