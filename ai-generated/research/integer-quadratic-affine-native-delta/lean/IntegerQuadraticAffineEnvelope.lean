module

public import RKCert.ReviewedNative.IntegerQuadraticAffineWord
public import RKCert.ReviewedNative.IntegerPackedPrefix
import Mathlib.Tactic.Ring

@[expose] public section

/-! Signed radix prefixes for quadratic affine words. The bound
uses the true coefficient-list norm, not cancellation in the
scalar value. Both real and square-root coordinates are checked. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.QuadraticAffine
open Packing Polynomial

def weight (a : Base) : ℕ := a.re.natAbs+2*a.im.natAbs
def qnorm (p : QL) : ℕ := Packing.norm p.1+2*Packing.norm p.2

theorem weight_intCast (z : ℤ) : weight (z:Base)=z.natAbs := by
  simp [weight]

theorem norm_const (a : Base) : qnorm (qconst a)=weight a := by
  simp [qnorm,qconst,weight,Packing.norm]

theorem norm_add_pair (p q : QL) : qnorm (qadd p q)≤qnorm p+qnorm q := by
  have hr:=Packing.norm_add p.1 q.1
  have hi:=Packing.norm_add p.2 q.2
  unfold qnorm qadd
  exact (Nat.add_le_add hr (Nat.mul_le_mul_left 2 hi)).trans
    (le_of_eq (by ring))

theorem norm_scale_pair (a : Base) (p : QL) :
    qnorm (qscale a p)≤weight a*qnorm p := by
  have hr:=Packing.norm_add (IntegerPolyRootReplay.scale a.re p.1)
    (IntegerPolyRootReplay.scale (2*a.im) p.2)
  have hi:=Packing.norm_add (IntegerPolyRootReplay.scale a.re p.2)
    (IntegerPolyRootReplay.scale a.im p.1)
  simp only [Packing.norm_scale,Int.natAbs_mul,show (2:ℤ).natAbs=2 from rfl] at hr
  simp only [Packing.norm_scale] at hi
  unfold qnorm qscale weight
  calc
    _≤(a.re.natAbs*Packing.norm p.1+2*a.im.natAbs*Packing.norm p.2)+
        2*(a.re.natAbs*Packing.norm p.2+a.im.natAbs*Packing.norm p.1) :=
      Nat.add_le_add hr (Nat.mul_le_mul_left 2 hi)
    _≤(a.re.natAbs*Packing.norm p.1+2*a.im.natAbs*Packing.norm p.2)+
        2*(a.re.natAbs*Packing.norm p.2+a.im.natAbs*Packing.norm p.1)+
        2*a.im.natAbs*Packing.norm p.2 := Nat.le_add_right _ _
    _=_ := by ring

theorem norm_shift_pair (p : QL) : qnorm (qshift p)=qnorm p := by
  simp [qnorm,qshift,Packing.norm]

theorem norm_affine (a b : Base) (p : QL) :
    qnorm (qaffine a b p)≤(weight a+weight b)*qnorm p := by
  rw [qaffine,Nat.add_mul]
  exact (norm_add_pair _ _).trans
    (Nat.add_le_add (norm_scale_pair a p)
      (by rw [norm_shift_pair]; exact norm_scale_pair b p))

/-- A bound for any affine Horner word with individually bounded
inputs. The evaluation on the right uses only nonnegative scalars. -/
theorem horner_bound {α : Type*} (a b : Base) (t : List α)
    (read : α→QL) (cap : α→ℕ) (bound : ∀p∈t,qnorm (read p)≤cap p) :
    qnorm (qhorner a b (t.map read))≤
      horner (weight a+weight b) (t.map cap) := by
  induction t with
  | nil=>rfl
  | cons p t ih=>
    have head := bound p (by simp)
    have tail := ih (fun q h=>bound q (List.mem_cons_of_mem p h))
    change qnorm (qadd (read p) (qaffine a b (qhorner a b (t.map read))))≤
      cap p+(weight a+weight b)*horner (weight a+weight b) (t.map cap)
    exact (norm_add_pair _ _).trans (Nat.add_le_add head
      ((norm_affine a b _).trans (Nat.mul_le_mul_left _ tail)))

def sliceEnvelope (a0 a1 b0 b1 : Base) (t : List ZP) : ℕ :=
  horner (weight b0+weight b1)
    (t.map (fun p=>horner (weight a0+weight a1) (p.map Int.natAbs)))

theorem slice_weight_bound (a0 a1 b0 b1 : Base) (t : List ZP) :
    qnorm (slice a0 a1 b0 b1 t)≤sliceEnvelope a0 a1 b0 b1 t := by
  unfold slice sliceEnvelope
  apply horner_bound
  intro p _
  apply horner_bound
  intro a _
  exact le_of_eq ((norm_const (a:Base)).trans (weight_intCast a))

private theorem norm_shift_list (p : ZP) (j : ℕ) :
    Packing.norm (IntegerPolyRootReplay.shift p j)=Packing.norm p := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change (0:ℤ).natAbs+Packing.norm (IntegerPolyRootReplay.shift p j)=Packing.norm p
    rw [show (0:ℤ).natAbs=0 from rfl,zero_add,ih]

private theorem shift_singleton_getD (a : ℤ) (j n : ℕ) :
    (IntegerPolyRootReplay.shift [a] j).getD n 0=if n=j then a else 0 := by
  induction j generalizing n with
  | zero=>cases n <;> simp [IntegerPolyRootReplay.shift]
  | succ j ih=>
    cases n with
    | zero=>simp [IntegerPolyRootReplay.shift]
    | succ n=>simpa only [IntegerPolyRootReplay.shift,List.getD_cons_succ,Nat.succ.injEq] using ih n

private theorem norm_shift_singleton (a : ℤ) (j : ℕ) :
    Packing.norm (IntegerPolyRootReplay.shift [a] j)=a.natAbs := by
  calc
    _=Packing.norm [a] := norm_shift_list [a] j
    _=_ := by simp [Packing.norm]

private theorem read_shift_singleton (a : ℤ) (j B : ℕ) :
    IntegerPolyRootReplay.eval (IntegerPolyRootReplay.shift [a] j) (B:ℤ)=(B:ℤ)^j*a := by
  calc
    _=(B:ℤ)^j*IntegerPolyRootReplay.eval [a] (B:ℤ) := eval_shift [a] j (B:ℤ)
    _=_ := by simp [IntegerPolyRootReplay.eval]

/-- A pair of congruences at the same positive radix specifies
the whole prefix through j. No bound on the truncation length
of the original coefficient list is imposed. -/
theorem paired_prefix_of_congruences (p : QL) (B j : ℕ) (z : Base)
    (small : qnorm p+z.re.natAbs+z.im.natAbs<B)
    (recheck : ((packedRead (B:ℤ) p).re-(B:ℤ)^j*z.re)%(B:ℤ)^(j+1)=0)
    (imcheck : ((packedRead (B:ℤ) p).im-(B:ℤ)^j*z.im)%(B:ℤ)^(j+1)=0) :
    ∀n<j+1,(polynomial p).coeff n=if n=j then z else 0 := by
  have sr : Packing.norm p.1+Packing.norm (IntegerPolyRootReplay.shift [z.re] j)<B := by
    rw [norm_shift_singleton]
    unfold qnorm at small
    omega
  have si : Packing.norm p.2+Packing.norm (IntegerPolyRootReplay.shift [z.im] j)<B := by
    rw [norm_shift_singleton]
    unfold qnorm at small
    omega
  have dr : (B:ℤ)^(j+1)∣IntegerPolyRootReplay.eval p.1 (B:ℤ)-
      IntegerPolyRootReplay.eval (IntegerPolyRootReplay.shift [z.re] j) (B:ℤ) := by
    rw [read_shift_singleton,Int.dvd_iff_emod_eq_zero]
    exact recheck
  have di : (B:ℤ)^(j+1)∣IntegerPolyRootReplay.eval p.2 (B:ℤ)-
      IntegerPolyRootReplay.eval (IntegerPolyRootReplay.shift [z.im] j) (B:ℤ) := by
    rw [read_shift_singleton,Int.dvd_iff_emod_eq_zero]
    exact imcheck
  intro n hn
  have pr:=Packing.packed_prefix_eq _ _ B (j+1) sr dr n hn
  have pi:=Packing.packed_prefix_eq _ _ B (j+1) si di n hn
  rw [shift_singleton_getD] at pr pi
  rw [polynomial_coeff]
  by_cases e : n=j
  · rw [ite_eq_left e]
    apply Zsqrtd.ext
    · simpa only [coefficient,ite_eq_left e] using pr
    · simpa only [coefficient,ite_eq_left e] using pi
  · rw [ite_eq_right e]
    apply Zsqrtd.ext
    · simpa only [coefficient,ite_eq_right e,Zsqrtd.re_zero] using pr
    · simpa only [coefficient,ite_eq_right e,Zsqrtd.im_zero] using pi

def atRadix (a0 a1 b0 b1 : Base) (t : List ZP) (B : ℕ) : Base :=
  scalarSlice (a0+a1*((B:ℤ):Base)) (b0+b1*((B:ℤ):Base)) t

def boundCheck (a0 a1 b0 b1 : Base) (t : List ZP) (B : ℕ) (z : Base) : Bool :=
  decide (sliceEnvelope a0 a1 b0 b1 t+z.re.natAbs+z.im.natAbs<B)

def reCheck (a0 a1 b0 b1 : Base) (t : List ZP) (B j : ℕ) (z : Base) : Bool :=
  decide (((atRadix a0 a1 b0 b1 t B).re-(B:ℤ)^j*z.re)%(B:ℤ)^(j+1)=0)

def imCheck (a0 a1 b0 b1 : Base) (t : List ZP) (B j : ℕ) (z : Base) : Bool :=
  decide (((atRadix a0 a1 b0 b1 t B).im-(B:ℤ)^j*z.im)%(B:ℤ)^(j+1)=0)

/-- The only checks required by the native coefficient theorem
are two scalar congruences and a scalar envelope comparison.
The polynomial is not expanded to perform the numerical checks. -/
theorem slice_prefix_of_checks (a0 a1 b0 b1 : Base) (t : List ZP) (B j : ℕ) (z : Base)
    (small : boundCheck a0 a1 b0 b1 t B z=true)
    (recheck : reCheck a0 a1 b0 b1 t B j z=true)
    (imcheck : imCheck a0 a1 b0 b1 t B j z=true) :
    ∀n<j+1,(slicePolynomial a0 a1 b0 b1 t).coeff n=if n=j then z else 0 := by
  rw [←polynomial_slice]
  have env : sliceEnvelope a0 a1 b0 b1 t+z.re.natAbs+z.im.natAbs<B :=
    of_decide_eq_true small
  have sb := slice_weight_bound a0 a1 b0 b1 t
  have val : packedRead (B:ℤ) (slice a0 a1 b0 b1 t)=atRadix a0 a1 b0 b1 t B :=
    packed_slice_read (B:ℤ) a0 a1 b0 b1 t
  apply paired_prefix_of_congruences _ B j z
  · omega
  · rw [val]
    exact of_decide_eq_true recheck
  · rw [val]
    exact of_decide_eq_true imcheck

end RKResearch.Certified.IntegerPolyRootReplay.QuadraticAffine
