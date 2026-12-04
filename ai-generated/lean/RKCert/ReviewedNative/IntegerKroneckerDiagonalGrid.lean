module

public import RKCert.ReviewedNative.IntegerKroneckerTransfer
public import RKCert.ReviewedNative.PolynomialFunctionGrid

@[expose] public section

/-! Prove an integral expression in three variables slice by slice. Polynomial
leaves contain the first variable. Each fixed integer slice is an ordinary
two-variable Kronecker certificate; only the final finite grid uses characteristic
zero. This module has no RK tableau hypotheses. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.DiagonalGrid
open Kronecker PolynomialFunctionGrid

inductive Formula where
  | atom (p : ZP)
  | u
  | v
  | add (a b : Formula)
  | sub (a b : Formula)
  | mul (a b : Formula)

def read {R : Type*} [CommRing R] (g u v : R) : Formula→R
  | .atom p=>eval p g
  | .u=>u
  | .v=>v
  | .add a b=>read g u v a+read g u v b
  | .sub a b=>read g u v a-read g u v b
  | .mul a b=>read g u v a*read g u v b

def degree : Formula→ℕ
  | .atom p=>p.length-1
  | .u | .v=>0
  | .add a b | .sub a b=>max (degree a) (degree b)
  | .mul a b=>degree a+degree b

def slice (g : ℤ) : Formula→Circuit
  | .atom p=>.atom [eval p g]
  | .u=>.atom [0,1]
  | .v=>.y
  | .add a b=>.add (slice g a) (slice g b)
  | .sub a b=>.sub (slice g a) (slice g b)
  | .mul a b=>.mul (slice g a) (slice g b)

theorem at_integer {R : Type*} [CommRing R] (g : ℤ) (u v : R) (f : Formula) :
    Kronecker.value u v (slice g f)=read (g:R) u v f := by
  induction f with
  | atom p=>
    change ((eval p g:ℤ):R)+u*0=eval p (g:R)
    rw [mul_zero,add_zero]
    exact Kronecker.map_horner (Int.castRingHom R) g p
  | u=>simp [slice,Kronecker.value,read,eval]
  | v=>rfl
  | add a b x y=>exact congrArg₂ (fun a b:R=>a+b) x y
  | sub a b x y=>exact congrArg₂ (fun a b:R=>a-b) x y
  | mul a b x y=>exact congrArg₂ (fun a b:R=>a*b) x y

private theorem leaf_fits {K : Type*} [Field K] (p : ZP) :
    Fits (p.length-1) (fun g:K=>eval p g) := by
  induction p with
  | nil=>exact constant 0
  | cons b p ih=>
    cases p with
    | nil=>simpa only [List.length_cons,List.length_nil,eval,mul_zero,add_zero] using constant (b:K)
    | cons c p=>
      apply ((constant (b:K)).add (argument.mul ih)).raise
      simp only [List.length_cons,Nat.zero_max]
      omega

theorem fits {K : Type*} [Field K] (u v : K) (f : Formula) :
    Fits (degree f) (fun g=>read g u v f) := by
  induction f with
  | atom p=>exact leaf_fits p
  | u=>exact constant u
  | v=>exact constant v
  | add a b x y=>exact x.add y
  | sub a b x y=>exact x.sub y
  | mul a b x y=>exact x.mul y

theorem all_of_slices {K : Type*} [Field K] [CharZero K] {n : ℕ} (a b : Formula)
    (ha : degree a≤n) (hb : degree b≤n) (u v : K)
    (data : ∀i:Fin (n+1),Kronecker.value u v (slice (i.val:ℤ) a)=
      Kronecker.value u v (slice (i.val:ℤ) b)) (g : K) : read g u v a=read g u v b := by
  apply grid ((fits u v a).raise ha) ((fits u v b).raise hb) _ g
  intro i
  simpa only [at_integer,Int.cast_natCast] using data i

end RKResearch.Certified.IntegerPolyRootReplay.DiagonalGrid
