module

public import SDIRKSevenConcreteMixedData

@[expose] public section

/-! # Projection through the small mixed anchor arithmetic program -/
namespace RKResearch.Certified.MixedResidue

structure ProgramMap (A : Type u) (B : Type v) [Arithmetic A] [Arithmetic B] where
  f : A→B
  int : ∀ n : Int, f (n:A)=(n:B)
  add : ∀ x y, f (x+y)=f x+f y
  mul : ∀ x y, f (x*y)=f x*f y
  neg : ∀ x, f (-x)= -f x
  inv : ∀ x, f (x⁻¹)=(f x)⁻¹

namespace ProgramMap

variable {A : Type u} {B : Type v} [Arithmetic A] [Arithmetic B] (h : ProgramMap A B)

attribute [local simp] ProgramMap.int ProgramMap.add ProgramMap.mul ProgramMap.neg ProgramMap.inv

@[simp] theorem num (n : Nat) : h.f (numR n)=numR n := h.int (Int.ofNat n)

@[simp] theorem sub (x y : A) : h.f (subR x y)=subR (h.f x) (h.f y) := by simp [subR]

@[simp] theorem div (x y : A) : h.f (divR x y)=divR (h.f x) (h.f y) := by simp [divR]

@[simp] theorem power (x : A) (n : Nat) : h.f (powR x n)=powR (h.f x) n := by
  induction n with
  | zero => simp [powR]
  | succ n ih => simp [powR,ih]

@[simp] theorem horner_map (x : A) (a : List Int) :
    h.f (horner x a)=horner (h.f x) a := by
  induction a with
  | nil => simp [horner]
  | cons c a ih =>
    change h.f ((c:A)+x*horner x a)=(c:B)+h.f x*horner (h.f x) a
    simp [ih]

@[simp] theorem bihorner_map (z v : A) (a : List (List Int)) :
    h.f (bihorner z v a)=bihorner (h.f z) (h.f v) a := by
  induction a with
  | nil => simp [bihorner]
  | cons c a ih =>
    change h.f (horner z c+v*bihorner z v a)=horner (h.f z) c+h.f v*bihorner (h.f z) (h.f v) a
    simp [ih]

@[simp] theorem addCoeffs_map (a b : List A) :
    (addCoeffs a b).map h.f=addCoeffs (a.map h.f) (b.map h.f) := by
  induction a generalizing b with
  | nil => simp [addCoeffs]
  | cons c a ih => cases b <;> simp [addCoeffs,ih]

@[simp] theorem nodalCons_map (x : A) (a : List A) :
    (nodalCons x a).map h.f=nodalCons (h.f x) (a.map h.f) := by
  simp [nodalCons,List.map_map,Function.comp_def]

@[simp] theorem nodalCoeffs_map (a : List A) :
    (nodalCoeffs a).map h.f=nodalCoeffs (a.map h.f) := by
  induction a with
  | nil => simp [nodalCoeffs]
  | cons c a ih =>
    change (nodalCons c (nodalCoeffs a)).map h.f=nodalCons (h.f c) (nodalCoeffs (a.map h.f))
    simp [ih]

@[simp] theorem meanFrom_map (z : A) (j : Nat) (a : List A) :
    h.f (meanFrom z j a)=meanFrom (h.f z) j (a.map h.f) := by
  induction a generalizing j with
  | nil => simp [meanFrom]
  | cons c a ih => simp [meanFrom,ih]

@[simp] theorem withP₂_map (a : List A) :
    (withP₂ a).map h.f=withP₂ (a.map h.f) := by
  simp [withP₂,List.map_map,Function.comp_def]

set_option maxHeartbeats 5000000 in
theorem anchorCore_map (z v a c : A) :
    (h.f (anchorCore z v a c).1,h.f (anchorCore z v a c).2)=
      anchorCore (h.f z) (h.f v) (h.f a) (h.f c) := by
  simp [anchorCore,anchorCoreOn,samples,Trio.map,Trio.zip,det3,lerp3,kappa,seedAt,primitiveAt]

theorem gateProgram_map (z : A) :
    ⟨h.f (gateProgram z).r0,h.f (gateProgram z).r1,h.f (gateProgram z).r2⟩=gateProgram (h.f z) := by
  simp only [gateProgram,spacing,div,num,bihorner_map,horner_map]
  have e := anchorCore_map h z (spacing z)
    (divR (z * divR (bihorner z (spacing z) centerLCoeffs) (numR 5040))
           (divR (bihorner z (spacing z) centerTCoeffs) (numR 720)))
    (divR (z * divR (bihorner z (spacing z) centerMCoeffs) (numR 5040))
           (divR (bihorner z (spacing z) centerTCoeffs) (numR 720)))
  simp only [spacing,div,num,bihorner_map,horner_map,ProgramMap.mul] at e
  rw [← e]
end ProgramMap

end RKResearch.Certified.MixedResidue
end
