module

public import RKCert.ReviewedNative.IntegerPolyRootReplay
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

@[expose] public section

/-! A quadratic affine Horner word is stored as two integer coefficient
lists. The ordinary integer list operations are reused, rather than
introducing a second dense polynomial implementation. Its scalar read
and polynomial coefficient read agree in every commutative ring
receiving a map from the quadratic base. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.QuadraticAffine
open Polynomial

abbrev Base := Zsqrtd 2
abbrev QL := ZP × ZP

def qzero : QL := ([],[])
def qconst (a : Base) : QL := ([a.re],[a.im])
def qadd (p q : QL) : QL :=
  (IntegerPolyRootReplay.add p.1 q.1,IntegerPolyRootReplay.add p.2 q.2)
def qscale (a : Base) (p : QL) : QL :=
  (IntegerPolyRootReplay.add (IntegerPolyRootReplay.scale a.re p.1)
      (IntegerPolyRootReplay.scale (2*a.im) p.2),
   IntegerPolyRootReplay.add (IntegerPolyRootReplay.scale a.re p.2)
      (IntegerPolyRootReplay.scale a.im p.1))
def qshift (p : QL) : QL := (0::p.1,0::p.2)
def qaffine (a b : Base) (p : QL) : QL :=
  qadd (qscale a p) (qshift (qscale b p))
def qhorner (a b : Base) : List QL→QL
  | []=>qzero
  | p::t=>qadd p (qaffine a b (qhorner a b t))

def horner {R : Type*} [Semiring R] (x : R) : List R→R
  | []=>0
  | a::p=>a+x*horner x p

def scalarSlice {R : Type*} [CommRing R] (a b : R) (t : List ZP) : R :=
  horner b (t.map (fun p=>IntegerPolyRootReplay.eval p a))

def slice (a0 a1 b0 b1 : Base) (t : List ZP) : QL :=
  qhorner b0 b1 (t.map (fun p=>qhorner a0 a1 (p.map (fun c : ℤ=>qconst (c:Base)))))

def semRead {R : Type*} [CommRing R] (f : Base→+*R) (x : R) (p : QL) : R :=
  IntegerPolyRootReplay.eval p.1 x+
    f (Zsqrtd.sqrtd:Base)*IntegerPolyRootReplay.eval p.2 x

private theorem decompose (a : Base) :
    (a.re:Base)+(Zsqrtd.sqrtd:Base)*(a.im:Base)=a := by
  apply Zsqrtd.ext <;> simp

private theorem mapped_decompose {R : Type*} [CommRing R] (f : Base→+*R) (a : Base) :
    (a.re:R)+f (Zsqrtd.sqrtd:Base)*(a.im:R)=f a := by
  simpa only [map_add,map_mul,map_intCast] using congrArg f (decompose a)

section Read
variable {R : Type*} [CommRing R] (f : Base→+*R) (x : R)

theorem read_zero : semRead f x qzero=0 := by
  simp [semRead,qzero,IntegerPolyRootReplay.eval]

theorem read_const (a : Base) : semRead f x (qconst a)=f a := by
  simp only [semRead,qconst,IntegerPolyRootReplay.eval,mul_zero,add_zero]
  exact mapped_decompose f a

theorem read_add (p q : QL) : semRead f x (qadd p q)=semRead f x p+semRead f x q := by
  simp only [semRead,qadd,eval_add]
  ring

theorem read_scale (a : Base) (p : QL) :
    semRead f x (qscale a p)=f a*semRead f x p := by
  have sq : f (Zsqrtd.sqrtd:Base)*f (Zsqrtd.sqrtd:Base)=(2:R) := by
    simpa only [map_mul,map_ofNat] using congrArg f
      (show (Zsqrtd.sqrtd:Base)*Zsqrtd.sqrtd=2 by decide)
  simp only [semRead,qscale,eval_add,eval_scale,Int.cast_mul,Int.cast_ofNat]
  rw [←mapped_decompose f a,←sq]
  ring

theorem read_shift (p : QL) : semRead f x (qshift p)=x*semRead f x p := by
  simp only [semRead,qshift,IntegerPolyRootReplay.eval,Int.cast_zero,zero_add]
  ring

theorem read_affine (a b : Base) (p : QL) :
    semRead f x (qaffine a b p)=(f a+f b*x)*semRead f x p := by
  rw [qaffine,read_add,read_scale,read_shift,read_scale]
  ring

theorem read_horner (a b : Base) (t : List QL) :
    semRead f x (qhorner a b t)=horner (f a+f b*x) (t.map (semRead f x)) := by
  induction t with
  | nil=>exact read_zero f x
  | cons p t ih=>
    simp only [qhorner,read_add,read_affine,ih,List.map_cons,horner]

private theorem horner_intCast (z : R) (p : ZP) :
    horner z (p.map (fun a : ℤ=>(a:R)))=IntegerPolyRootReplay.eval p z := by
  induction p with
  | nil=>rfl
  | cons a p ih=>simp only [List.map_cons,horner,IntegerPolyRootReplay.eval,ih]

theorem read_slice (a0 a1 b0 b1 : Base) (t : List ZP) :
    semRead f x (slice a0 a1 b0 b1 t)=
      scalarSlice (f a0+f a1*x) (f b0+f b1*x) t := by
  unfold slice scalarSlice
  rw [read_horner]
  apply congrArg (horner (f b0+f b1*x))
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p _
  rw [read_horner]
  simp only [List.map_map,Function.comp_def,read_const,map_intCast,horner_intCast]

end Read

/-- This read uses just two integer Horner evaluations when the
indeterminate is an integer radix. -/
def packedRead (x : ℤ) (p : QL) : Base :=
  ⟨IntegerPolyRootReplay.eval p.1 x,IntegerPolyRootReplay.eval p.2 x⟩

private theorem eval_intCast (p : ZP) (x : ℤ) :
    ((IntegerPolyRootReplay.eval p x:ℤ):Base)=IntegerPolyRootReplay.eval p (x:Base) := by
  induction p with
  | nil=>simp [IntegerPolyRootReplay.eval]
  | cons a p ih=>simp only [IntegerPolyRootReplay.eval,Int.cast_id,Int.cast_add,Int.cast_mul,ih]

theorem read_at_integer (x : ℤ) (p : QL) :
    semRead (RingHom.id Base) (x:Base) p=packedRead x p := by
  unfold semRead
  rw [RingHom.id_apply,←eval_intCast,←eval_intCast]
  exact decompose (packedRead x p)

theorem packed_slice_read (x : ℤ) (a0 a1 b0 b1 : Base) (t : List ZP) :
    packedRead x (slice a0 a1 b0 b1 t)=
      scalarSlice (a0+a1*(x:Base)) (b0+b1*(x:Base)) t := by
  simpa only [read_at_integer,RingHom.id_apply] using
    read_slice (RingHom.id Base) (x:Base) a0 a1 b0 b1 t

noncomputable def polynomial (p : QL) : Base[X] :=
  semRead (C : Base→+*Base[X]) X p

def coefficient (p : QL) (j : ℕ) : Base := ⟨p.1.getD j 0,p.2.getD j 0⟩

private theorem int_list_coeff (p : ZP) (j : ℕ) :
    (IntegerPolyRootReplay.eval p (X:Base[X])).coeff j=(p.getD j 0:Base) := by
  induction p generalizing j with
  | nil=>rw [IntegerPolyRootReplay.eval,coeff_zero,List.getD_nil,Int.cast_zero]
  | cons a p ih=>
    have ca : (a:Base[X])=C (a:Base) := (map_intCast (C : Base→+*Base[X]) a).symm
    cases j with
    | zero=>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_zero,coeff_X_mul_zero,
        add_zero,List.getD_cons_zero]
    | succ j=>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,
        List.getD_cons_succ,ih]

theorem polynomial_coeff (p : QL) (j : ℕ) :
    (polynomial p).coeff j=coefficient p j := by
  rw [polynomial,semRead,coeff_add,coeff_C_mul,int_list_coeff,int_list_coeff]
  exact decompose (coefficient p j)

noncomputable def slicePolynomial (a0 a1 b0 b1 : Base) (t : List ZP) : Base[X] :=
  scalarSlice (C a0+C a1*X) (C b0+C b1*X) t

theorem polynomial_slice (a0 a1 b0 b1 : Base) (t : List ZP) :
    polynomial (slice a0 a1 b0 b1 t)=slicePolynomial a0 a1 b0 b1 t :=
  read_slice (C : Base→+*Base[X]) X a0 a1 b0 b1 t

end RKResearch.Certified.IntegerPolyRootReplay.QuadraticAffine
