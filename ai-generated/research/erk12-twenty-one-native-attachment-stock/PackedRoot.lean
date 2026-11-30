module

public import HornerCore

/-! Stock signed integer polynomial packing. Kernel arithmetic uses one
big integer evaluation rather than materializing polynomial products. -/

@[expose] public section
namespace ERK12Native.PackedRoot
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

noncomputable section

def norm (p : List Int) : Nat := (p.map Int.natAbs).sum

theorem norm_add (p q : List Int) : norm (ERK12Native.add p q) ≤ norm p+norm q := by
  induction p generalizing q with
  | nil => simp [norm,ERK12Native.add]
  | cons a p ih =>
    cases q with
    | nil => simp [norm,ERK12Native.add]
    | cons b q =>
      have h := Nat.add_le_add (Int.natAbs_add_le a b) (ih q)
      simpa only [ERK12Native.add,norm,List.map_cons,List.sum_cons,
        Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

theorem norm_scale (a : Int) (p : List Int) : norm (smul a p)=a.natAbs*norm p := by
  induction p with
  | nil => simp [norm,smul]
  | cons b p ih =>
    change (a*b).natAbs+norm (smul a p)=a.natAbs*(b.natAbs+norm p)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

theorem norm_mul (p q : List Int) : norm (ERK12Native.mul p q) ≤ norm p*norm q := by
  induction p with
  | nil => simp [norm,ERK12Native.mul]
  | cons a p ih =>
    have h := norm_add (smul a q) (0::ERK12Native.mul p q)
    rw [norm_scale] at h
    change norm (ERK12Native.add (smul a q) (0::ERK12Native.mul p q)) ≤
      a.natAbs * norm q+(0+norm (ERK12Native.mul p q)) at h
    rw [Nat.zero_add] at h
    exact Nat.le_trans h (by
      change a.natAbs*norm q+norm (ERK12Native.mul p q) ≤ (a.natAbs+norm p)*norm q
      rw [Nat.add_mul]
      exact Nat.add_le_add_left ih _)

def sub (p q : List Int) : List Int := ERK12Native.add p (smul (-1) q)

theorem norm_sub (p q : List Int) : norm (sub p q) ≤ norm p+norm q := by
  unfold sub
  have h := norm_add p (smul (-1) q)
  rw [norm_scale,show (-1:Int).natAbs=1 by decide,Nat.one_mul] at h
  exact h

private theorem minusOne {K : Type u} [CommRing K] : (Int.cast (-1:Int):K)=-(1:K) := by
  rw [Ring.intCast_neg,Ring.intCast_one]

theorem ev_sub {K : Type u} [CommRing K] (x : K) (p q : List Int) :
    ev x (sub p q)=ev x p-ev x q := by
  rw [sub,ev_add,ev_scale,minusOne]
  grind only

theorem packed_zero {B : Nat} {p : List Int} (hb : norm p<B) (hp : ev (Int.ofNat B) p=0)
    {K : Type u} [CommRing K] (x : K) : ev x p=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change a.natAbs+norm p<B at hb
    change a+Int.ofNat B*ev (Int.ofNat B) p=0 at hp
    have ht : norm p<B := by omega
    have hh : a.natAbs<B := by omega
    have hz : ev (Int.ofNat B) p=0 := by
      by_cases hc : ev (Int.ofNat B) p=0
      · exact hc
      · exfalso
        have e : a=-(Int.ofNat B*ev (Int.ofNat B) p) := by omega
        have e2 : a.natAbs=B*(ev (Int.ofNat B) p).natAbs := by
          rw [e,Int.natAbs_neg,Int.natAbs_mul]
          rfl
        have absP : 0<(ev (Int.ofNat B) p).natAbs := by
          exact Int.natAbs_pos.mpr hc
        have hm := Nat.mul_le_mul_left B (show 1≤(ev (Int.ofNat B) p).natAbs from by omega)
        omega
    have ha : a=0 := by simpa only [hz, Int.mul_zero, Int.add_zero] using hp
    rw [ev,ha,ih ht hz,Ring.intCast_zero,Semiring.mul_zero,Semiring.add_zero]

inductive Expr
  | atom (p : List Int)
  | plus (p q : Expr)
  | minus (p q : Expr)
  | times (p q : Expr)
  | scale (a : Int) (p : Expr)

def data : Expr→List Int
  | .atom p=>p
  | .plus p q=>ERK12Native.add (data p) (data q)
  | .minus p q=>sub (data p) (data q)
  | .times p q=>ERK12Native.mul (data p) (data q)
  | .scale a p=>smul a (data p)

def bound : Expr→Nat
  | .atom p=>norm p
  | .plus p q | .minus p q=>bound p+bound q
  | .times p q=>bound p*bound q
  | .scale a p=>a.natAbs*bound p

def read {K : Type u} [CommRing K] (x : K) : Expr→K
  | .atom p=>ev x p
  | .plus p q=>read x p+read x q
  | .minus p q=>read x p-read x q
  | .times p q=>read x p*read x q
  | .scale a p=>(Int.cast a:K)*read x p

theorem data_eval {K : Type u} [CommRing K] (x : K) (p : Expr) :
    ev x (data p)=read x p := by
  induction p <;> simp_all only [data,read,ev_add,ev_sub,ev_mul,ev_scale]

theorem data_bound (p : Expr) : norm (data p) ≤ bound p := by
  induction p with
  | atom p => exact Nat.le_refl _
  | plus p q hp hq => exact Nat.le_trans (norm_add _ _) (Nat.add_le_add hp hq)
  | minus p q hp hq => exact Nat.le_trans (norm_sub _ _) (Nat.add_le_add hp hq)
  | times p q hp hq => exact Nat.le_trans (norm_mul _ _) (Nat.mul_le_mul hp hq)
  | scale a p hp =>
    rw [data,bound,norm_scale]
    exact Nat.mul_le_mul_left _ hp

/-- A zero packed expression under a verified coefficient bound is zero
at every commutative ring evaluation point. -/
theorem expr_zero {K : Type u} [CommRing K] (v : K) {B : Nat} {p : Expr}
    (hbound : bound p<B) (he : read (Int.ofNat B) p=0) : read v p=0 := by
  have hp : norm (data p)<B := Nat.lt_of_le_of_lt (data_bound p) hbound
  have h0 : ev (Int.ofNat B) (data p)=0 := by rw [data_eval,he]
  simpa only [data_eval] using packed_zero hp h0 v

structure Cert where
  bits : Nat
  mult : Int
  quot : List Int

def folded (c : Cert) (base : List Int) (e : Expr) : Expr :=
  .minus (.scale c.mult e) (.times (.atom base) (.atom c.quot))

def Cert.check (base : List Int) (e : Expr) (c : Cert) : Bool :=
  (read (Int.ofNat (2^c.bits)) (folded c base e)==0) &&
    decide (bound (folded c base e) < 2^c.bits) &&
    (c.mult != 0)

theorem Cert.sound {K : Type u} [Field K] (v : K) (base : List Int) (e : Expr) (c : Cert)
    (hbase : ev v base=0) (hclear : (Int.cast c.mult:K)≠0)
    (h : c.check base e=true) : read v e=0 := by
  simp only [Cert.check,Bool.and_eq_true] at h
  have z := expr_zero v (of_decide_eq_true h.1.2) (eq_of_beq h.1.1)
  simp only [folded,read,hbase,Semiring.zero_mul] at z
  have t : (Int.cast c.mult:K)*read v e=0 := by grind only
  have h0 := congrArg (fun u : K=>(Int.cast c.mult:K)⁻¹*u) t
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel hclear,
    Semiring.one_mul,Semiring.mul_zero] at h0
  exact h0

end
end ERK12Native.PackedRoot

#print axioms ERK12Native.PackedRoot.Cert.sound
