module

public import RKCert.ReviewedNative.SDIRK8ClockFirstRatioCofactorDegree
public import RKCert.ReviewedNative.SDIRK8ValuationClockTensor

@[expose] public section

/-! Interpolation is in the first ratio only. In particular the nested
sum/product tensor uses total degree, not an assumed bidegree bound. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
open IntegerPolyRootReplay PolynomialFunctionGrid SymmetricSource

variable {K : Type*} [Field K]

def triangleDegree : List (List ZP) → ℕ
  | []=>0
  | [p]=>p.length-1
  | p::q::r=>max (p.length-1) (1+triangleDegree (q::r))

private theorem hornerF {a : K→K} (h : Fits 1 a) (t : List K) :
    Fits (t.length-1) (fun u=>horner (a u) t) := by
  induction t with
  | nil=>exact constant 0
  | cons x t ih =>
    cases t with
    | nil=>
      change Fits 0 (fun u=>x+a u*0)
      simpa only [mul_zero,add_zero] using constant x
    | cons y q=>
      apply ((constant x).add (h.mul ih)).raise
      simp only [List.length_cons,Nat.zero_max]
      omega

private theorem tensorF (g : K) {a b : K→K} (ha : Fits 1 a) (hb : Fits 1 b) (t : List (List ZP)) :
    Fits (triangleDegree t) (fun u=>tensorValue g (a u) (b u) t) := by
  have col (p : List ZP) : Fits (p.length-1) (fun u=>horner (a u) (p.map (fun f=>eval f g))) := by
    simpa only [List.length_map] using hornerF ha (p.map (fun f=>eval f g))
  induction t with
  | nil=>exact constant 0
  | cons p t ih=>
    cases t with
    | nil=>
      simpa only [tensorValue,List.map_cons,List.map_nil,horner,mul_zero,add_zero,triangleDegree] using col p
    | cons q l=>exact (col p).add (hb.mul ih)

private theorem powF {n : ℕ} {a : K→K} (h : Fits n a) (k : ℕ) : Fits (k*n) (fun u=>(a u)^k) := by
  induction k with
  | zero=>simpa only [Nat.zero_mul,pow_zero] using constant (1:K)
  | succ k ih=>simpa only [Nat.succ_mul,pow_succ] using ih.mul h

private theorem guardF (g v : K) : Fits 6 (fun u=>integralGuard g u v) := by
  have h : Fits 1 (fun u:K=>u):=argument
  have s₁ : Fits 1 (fun u:K=>u-1):=h.sub (constant 1)
  have s₂ : Fits 1 (fun u:K=>u-2):=h.sub (constant 2)
  have first:=(((constant (g^4)).mul (powF h 3)).mul (powF s₁ 2)).mul s₂
  have next:=(first.mul (constant (v^3))).mul (constant ((v-1)^2))
  exact next.mul (constant (v-2))

theorem coefficients_triangle : triangleDegree coefficients=18 := by decide

theorem scaled_fits (g v : K) : Fits 36 (fun u=>10070523904*(integralGuard g u v)^3*
    tensorValue g (u+v) (u*v) coefficients) := by
  have a : Fits 1 (fun u:K=>u+v):=argument.add (constant v)
  have b : Fits 1 (fun u:K=>u*v):=argument.mul (constant v)
  have h:=tensorF g a b coefficients
  rw [coefficients_triangle] at h
  exact ((constant 10070523904).mul (powF (guardF g v) 3)).mul h

theorem all_of_slices [CharZero K] (g u v : K)
    (h : ∀ i : Fin 37,integralCofactor g (i.val:K) v=
      10070523904*(integralGuard g (i.val:K) v)^3*
      tensorValue g ((i.val:K)+v) ((i.val:K)*v) coefficients) :
    integralCofactor g u v=10070523904*(integralGuard g u v)^3*
      tensorValue g (u+v) (u*v) coefficients :=
  grid (integral_fits g v) (scaled_fits g v) h u

end RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
