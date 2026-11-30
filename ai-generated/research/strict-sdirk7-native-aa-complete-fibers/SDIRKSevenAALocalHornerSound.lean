module
public import SDIRKSevenAALocalHornerProgram
public import SDIRKSevenNormalizedVectorSound
public import SDIRKSevenAAZWLeadSound

@[expose] public section
namespace RKResearch.Certified.MixedResidue.TowerVector

open scoped BigOperators
noncomputable section

variable {A D : Type*} [Arithmetic A] [CommRing D]
local instance : Arithmetic D := AAFour.ringArith D
variable (h : ProgramMap A D) (z : D) (zero : A→Bool) (zz : ∀ a,zero a=true→h.f a=0)
variable {d : Nat} (rel : Vec A d) (zr : ure h.f z rel.val=z^(d+1))

include zz zr in
/-- Specialized shift-Horner is exact in the whole quotient. -/
theorem normalizedHorner_read (xs : List A) :
    ure h.f z (normalizedHorner zero rel xs).val=ure h.f z xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change ure h.f z (addCoeffs [a] (gShift zero rel (normalizedHorner zero rel xs)).val)=_
    rw [ure_add,ure_shift h z zero zz _ _ zr,ih,ure_cons]
    simp [ure]

include zz zr in
/-- The splitting identity binds any verified high-block cache to the
same literal entire Horner chain. -/
theorem normalizedHornerFrom_read (base : Vec A d) (xs : List A) :
    ure h.f z (normalizedHornerFrom zero rel base xs).val =
      ure h.f z xs+z^xs.length*ure h.f z base.val := by
  induction xs with
  | nil => simp [normalizedHornerFrom,ure]
  | cons a xs ih =>
    change ure h.f z (addCoeffs [a] (gShift zero rel (normalizedHornerFrom zero rel base xs)).val)=_
    rw [ure_add,ure_shift h z zero zz _ _ zr,ih,ure_cons]
    simp [ure,List.length_cons,pow_succ]; ring

#print axioms normalizedHorner_read
#print axioms normalizedHornerFrom_read

end
end RKResearch.Certified.MixedResidue.TowerVector

namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.FiniteFreeResidueLift
open TowerVector (ure ure_cons fill read_fill embedProgram normalPolynomial normalizedRead)
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false

theorem wholeZColumn_read (a : Spectral101Entry) (t : List (List Int)) (j : Nat) :
    res101ReadVal a (wholeZColumn a t j)=(readZColumn t j).eval₂ (Int.castRingHom (AAFactorE a)) (aaFactorS a) := by
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (Res101 a) := ringArith (Res101 a)
  change (res101Read a).f (horner (res101S a) (jetColumn t j))=_
  rw [ProgramMap.horner_map (res101Read a),
    show (res101Read a).f (res101S a)=root101 a from res101Read_root a,
    readZColumn,polyList_eval]
  exact (ure_horner _ _).symm

theorem wholeZFront_read (a : Spectral101Entry) (i : Fin 31) :
    res101ReadVal a (wholeZFront a i)=aaFactorF a i := wholeZColumn_read a _ _

def wholeZActualInv (a : Spectral101Entry) (r : WholeZRows) : AAFactorE a :=
  res101ReadVal a (wholeZInverse a r)

theorem wholeZActualInv_mul (a : Spectral101Entry) (r : WholeZRows)
    (f : wholeZHeadPassed a r=true) : wholeZActualInv a r*aaFactorF a (Fin.last 30)=1 :=
  aaFLeadEntry_sound a r.fInverse f

/-- Exact native consequences in the literal whole F quotient. -/
structure WholeZTyped (a : Spectral101Entry) (p : (AAFactorE a)[X]) where
  hV : MonicQuotient.Q p
  qI : MonicQuotient.Q p
  hBezout : let Z := MonicQuotient.root p
    let φ := algebraMap (AAFactorE a) (MonicQuotient.Q p)
    hV*aaProjectionH Z (φ (aaFactorS a))=Z-φ (aaFactorActualZ a)
  qLead : let Z := MonicQuotient.root p
    let φ := algebraMap (AAFactorE a) (MonicQuotient.Q p)
    qI*aaQColumn Z (φ (aaFactorS a)) (Fin.last 3)=1

theorem wholeZQLiteral_read {D : Type*} [CommRing D] (z s : D) :
    ure (fun c:Int=>(c:D)) z wholeZQLiteral=aaQColumn z s (Fin.last 3) := by
  rw [aaQColumn,coeffBivMap_apply]
  change ure (fun c:Int=>(c:D)) z wholeZQLiteral =
    ure (ure (fun c:Int=>(c:D)) z) s [wholeZQLiteral]
  simp [ure]

/-- Read the actual high-product and Q-leading checks. These premises
remain distinct so their optional compiler lines may be independent. -/
def wholeZTyped_of_replays (a : Spectral101Entry) (r : WholeZRows)
    (fOk : wholeZHeadPassed a r=true) (hOk : wholeZBezoutPassed a r=true)
    (qOk : wholeZQLeaderPassed a r=true) :
    WholeZTyped a (aaFactorZPoly a (wholeZActualInv a r)) := by
  letI : Arithmetic Nat := mod101Scalar
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (Res101 a) := ringArith (Res101 a)
  letI : Arithmetic (WholeZV a) := wholeZOps a r
  let b := wholeZFront a
  let n := wholeZInverse a r
  let e := res101Read a
  let p := normalPolynomial e b n
  let D := MonicQuotient.Q p
  let z := MonicQuotient.root p
  let φ := algebraMap (AAFactorE a) D
  letI : Arithmetic D := ringArith D
  have lead : e.f (n*b (Fin.last 30))=1 := res101One_sound a _ fOk
  let m : ProgramMap (WholeZV a) D := normalizedRead e b n (res101Zero a) (res101Zeros_sound a) lead
  let c : ProgramMap (Spectral101V a) D := embedProgram e φ
  let rel := wholeZRel a r
  have read (v : WholeZV a) : m.f v=ure c.f z v.val := rfl
  have rEq : ure c.f z rel.val=z^(29+1) := TowerVector.normalizedVec_relation e b n lead
  have empty0 : c.f (numR 0)=0 := by simp only [c.num,native_num,Nat.cast_zero]
  have c0 (v : Spectral101V a) (h : res101Zero a v=true) : c.f v=0 := by
    change φ (res101ReadVal a v)=0
    rw [res101Zeros_sound a v h,map_zero]
  have const (v : Spectral101V a) : m.f (TowerVector.gConst v)=φ (e.f v) := by
    rw [read]; change ure c.f z [v]=_
    calc
      _ = c.f v := by simp [ure]
      _ = _ := rfl
  have root : m.f (TowerVector.gRoot 28)=z := by
    rw [read]; change ure c.f z [numR 0,numR 1]=z
    simp [ure,c.num]
  let readRow : List Nat→D := fun xs=>φ (ure (fun n:Nat=>(n:AAFactorE a)) (aaFactorS a) xs)
  have rrow (x : Spectral101V a) : readRow (fill x)=c.f x := by
    have z0 : ((numR 0:Nat):AAFactorE a)=0 := by
      change ((0:Nat):AAFactorE a)=0
      exact Nat.cast_zero
    change φ (ure (fun n:Nat=>(n:AAFactorE a)) (aaFactorS a) (fill x))=φ (e.f x)
    rw [read_fill _ z0]
    rfl
  have pad (x : WholeZV a) : ure readRow z (wholeZPad a x)=m.f x := by
    change ure readRow z ((fill x).map fill)=_
    rw [ure_map_comp]
    have rfun : (fun w=>readRow (fill w))=c.f := funext rrow
    change ure (fun w=>readRow (fill w)) z (fill x)=_
    rw [rfun,read_fill _ empty0,read]
  have readH : m.f (wholeZH a r)=aaProjectionH z (φ (aaFactorS a)) := by
    rw [read]
    change ure c.f z (TowerVector.normalizedHorner (res101Zero a) rel (wholeZHR a)).val=_
    rw [TowerVector.normalizedHorner_read c z _ c0 rel rEq,wholeZHR,TowerVector.ure_ofFn]
    have col (i : Fin 93) : c.f (wholeZRear a i) =
        (secondaryInZ i).eval₂ (Int.castRingHom D) (φ (aaFactorS a)) := by
      change φ (res101ReadVal a (wholeZColumn a secondaryHCoeffs i.val))=_
      rw [wholeZColumn_read,hom_eval₂]
      congr 1
    simp only [col]
    exact secondaryInZ_read _ _
  have readQ : m.f (wholeZQ3 a r)=aaQColumn z (φ (aaFactorS a)) (Fin.last 3) := by
    rw [read]
    change ure c.f z (TowerVector.normalizedHorner (res101Zero a) rel
      (wholeZQLiteral.map (fun v:Int=>(v:Spectral101V a)))).val=_
    rw [TowerVector.normalizedHorner_read c z _ c0 rel rEq,ure_map_comp,←wholeZQLiteral_read]
    change ure (fun v : Int=>c.f (v:Spectral101V a)) z wholeZQLiteral=_
    simp only [c.int]
  let u := wholeZDecode a r.hCofactor
  let v := wholeZDecode a r.qInverse
  have bh := congrArg (ure readRow z) (beq_iff_eq.mp hOk)
  change ure readRow z (wholeZPad a (wholeZH a r*u))=
    ure readRow z (wholeZPad a ((TowerVector.gRoot 28) ⊖ TowerVector.gConst (res101Z a))) at bh
  rw [pad,pad,m.mul,m.sub,readH,root,const] at bh
  have bq := congrArg (ure readRow z) (beq_iff_eq.mp qOk)
  change ure readRow z (wholeZPad a (wholeZQ3 a r*v))=
    ure readRow z (wholeZPad a (numR 1:WholeZV a)) at bq
  rw [pad,pad,m.mul,m.num,readQ] at bq
  have typed : WholeZTyped a p := by
    refine ⟨m.f u,m.f v,?_,?_⟩
    · change m.f u*aaProjectionH z (φ (aaFactorS a))=z-φ (aaFactorActualZ a)
      rw [mul_comm (m.f u)]
      simpa only [subR,sub_eq_add_neg] using bh
    · change m.f v*aaQColumn z (φ (aaFactorS a)) (Fin.last 3)=1
      rw [mul_comm (m.f v)]
      simpa using bq
  have pe : p=aaFactorZPoly a (wholeZActualInv a r) := by
    have eqs : (fun i : Fin 31=>e.f (b i))=aaFactorF a := funext (wholeZFront_read a)
    change finiteMonic (fun i : Fin 31=>e.f (b i)) (wholeZActualInv a r)=_
    rw [eqs]
  exact pe ▸ typed

def wholeZTyped_of_passed (a : Spectral101Entry) (r : WholeZRows)
    (ok : wholeZPassed a r=true) : WholeZTyped a (aaFactorZPoly a (wholeZActualInv a r)) := by
  rw [wholeZPassed,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact wholeZTyped_of_replays a r ok.1 ok.2.1 ok.2.2

#print axioms wholeZTyped_of_replays
#print axioms wholeZTyped_of_passed

end
end RKResearch.Certified.MixedResidue.AAFour
end
