module
public import SDIRKSevenFastResidueSound
public import SDIRKSevenAALocalHornerSound

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.FiniteFreeResidueLift
open TowerVector (ure ure_cons fill read_fill embedProgram normalPolynomial normalizedRead)
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

structure WholeZFastTyped (a : Spectral101Entry) (r : WholeZRows) where
  leading : wholeZActualInv a r*aaFactorF a (Fin.last 30)=1
  whole : WholeZTyped a (aaFactorZPoly a (wholeZActualInv a r))

/-- The Horner/quotient proof does not depend on an implementation of
the base multiplication, only its correct ring-program interpretation. -/
def wholeZTyped_of_fast_check (a : Spectral101Entry) (r : WholeZRows) (iv : List Nat)
    (ok : wholeZFastTest a iv r=true) : WholeZFastTyped a r := by
  letI : Arithmetic Nat := mod101Scalar
  letI : Arithmetic (Spectral101V a) := fastRes101Ops a iv
  letI : Arithmetic (Res101 a) := ringArith (Res101 a)
  let e := fastRes101Read a iv
  have same (x : Spectral101V a) : e.f x=res101ReadVal a x := rfl
  let S := res101S a
  let b := fun i : Fin 31=>horner S (jetColumn primaryFCoeffs i.val)
  let d := fun i : Fin 93=>horner S (jetColumn secondaryHCoeffs i.val)
  let n := wholeZInverse a r
  let rel := TowerVector.normalizedVec b n
  letI : Arithmetic (WholeZV a) := TowerVector.gOps (res101Zero a) rel
  let ZH := TowerVector.normalizedHorner (res101Zero a) rel (List.ofFn d)
  let ZQ := TowerVector.normalizedHorner (res101Zero a) rel
    (wholeZQLiteral.map (fun i : Int=>(i:Spectral101V a)))
  let u := wholeZDecode a r.hCofactor
  let v := wholeZDecode a r.qInverse
  change (res101EqualOne a (n*b (Fin.last 30)) &&
    ((wholeZPad a (ZH*u)==wholeZPad a ((TowerVector.gRoot 28) ⊖ TowerVector.gConst (res101Z a))) &&
     (wholeZPad a (ZQ*v)==wholeZPad a (numR 1))))=true at ok
  simp only [Bool.and_eq_true] at ok
  have readS : e.f S=root101 a := (same S).trans (res101Read_root a)
  have readE (p : List (List Int)) (j : Nat) :
      e.f (horner S (jetColumn p j))=(readZColumn p j).eval₂
        (Int.castRingHom (AAFactorE a)) (aaFactorS a) := by
    rw [ProgramMap.horner_map e,readS,readZColumn,polyList_eval]
    exact (ure_horner _ _).symm
  let p := normalPolynomial e b n
  let D := MonicQuotient.Q p
  let z := MonicQuotient.root p
  let φ := algebraMap (AAFactorE a) D
  letI : Arithmetic D := ringArith D
  have lead : e.f (n*b (Fin.last 30))=1 :=
    (same _).trans (res101One_sound a _ ok.1)
  let m : ProgramMap (WholeZV a) D := normalizedRead e b n (res101Zero a)
      (fun p h=>(same p).trans (res101Zeros_sound a p h)) lead
  let c : ProgramMap (Spectral101V a) D := embedProgram e φ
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
    rw [same]
    rfl
  have pad (x : WholeZV a) : ure readRow z (wholeZPad a x)=m.f x := by
    change ure readRow z ((fill x).map fill)=_
    rw [ure_map_comp]
    have rfun : (fun w=>readRow (fill w))=c.f := funext rrow
    change ure (fun w=>readRow (fill w)) z (fill x)=_
    rw [rfun,read_fill _ empty0,read]
  have readH : m.f ZH=aaProjectionH z (φ (aaFactorS a)) := by
    rw [read]
    change ure c.f z (TowerVector.normalizedHorner (res101Zero a) rel (List.ofFn d)).val=_
    rw [TowerVector.normalizedHorner_read c z _ c0 rel rEq,TowerVector.ure_ofFn]
    have col (i : Fin 93) : c.f (d i) =
        (secondaryInZ i).eval₂ (Int.castRingHom D) (φ (aaFactorS a)) := by
      change φ (e.f (d i))=_
      rw [show e.f (d i)=_ from readE _ _,hom_eval₂]
      congr 1
    simp only [col]
    exact secondaryInZ_read _ _
  have readQ : m.f ZQ=aaQColumn z (φ (aaFactorS a)) (Fin.last 3) := by
    rw [read]
    change ure c.f z (TowerVector.normalizedHorner (res101Zero a) rel
      (wholeZQLiteral.map (fun v:Int=>(v:Spectral101V a)))).val=_
    rw [TowerVector.normalizedHorner_read c z _ c0 rel rEq,ure_map_comp,←wholeZQLiteral_read]
    change ure (fun v : Int=>c.f (v:Spectral101V a)) z wholeZQLiteral=_
    simp only [c.int]
  have bh := congrArg (ure readRow z) (beq_iff_eq.mp ok.2.1)
  change ure readRow z (wholeZPad a (ZH*u))=
    ure readRow z (wholeZPad a ((TowerVector.gRoot 28) ⊖ TowerVector.gConst (res101Z a))) at bh
  rw [pad,pad,m.mul,m.sub,readH,root,const] at bh
  have bq := congrArg (ure readRow z) (beq_iff_eq.mp ok.2.2)
  change ure readRow z (wholeZPad a (ZQ*v))=
    ure readRow z (wholeZPad a (numR 1:WholeZV a)) at bq
  rw [pad,pad,m.mul,m.num,readQ] at bq
  have alpha : e.f (res101Z a)=aaFactorActualZ a := same _
  have typed : WholeZTyped a p := by
    refine ⟨m.f u,m.f v,?_,?_⟩
    · change m.f u*aaProjectionH z (φ (aaFactorS a))=z-φ (aaFactorActualZ a)
      rw [mul_comm (m.f u)]
      simpa only [subR,sub_eq_add_neg,alpha] using bh
    · change m.f v*aaQColumn z (φ (aaFactorS a)) (Fin.last 3)=1
      rw [mul_comm (m.f v)]
      simpa using bq
  have pe : p=aaFactorZPoly a (wholeZActualInv a r) := by
    have eqs : (fun i : Fin 31=>e.f (b i))=aaFactorF a := funext (fun i=>readE _ _)
    have n0 : e.f n=wholeZActualInv a r := same _
    change finiteMonic (fun i : Fin 31=>e.f (b i)) (e.f n)=_
    rw [eqs,n0]
  have L : wholeZActualInv a r*aaFactorF a (Fin.last 30)=1 := by
    change res101ReadVal a n*aaFactorF a (Fin.last 30)=1
    have lp := lead
    rw [e.mul,readE, same n] at lp
    exact lp
  exact ⟨L,pe ▸ typed⟩

#print axioms wholeZTyped_of_fast_check

end
end RKResearch.Certified.MixedResidue.AAFour
end
