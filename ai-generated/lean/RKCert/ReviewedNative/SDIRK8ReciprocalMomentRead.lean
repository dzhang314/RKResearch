module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentKernel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Small finite factorial-moment pairing. Integrality is built into
the eight moments: they are 40320 times 1/(j+1)!, for 0≤j≤7.
The central form is alternating before any normalization or division. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

/-- The entire factorial readout has eight values, not a word table. -/
def massMoment : ℕ→ℕ
  | 0=>40320
  | 1=>20160
  | 2=>6720
  | 3=>1680
  | 4=>336
  | 5=>56
  | 6=>8
  | 7=>1
  | _=>0

theorem massMoment_step (j : ℕ) (h : j<7) :
    massMoment j=(j+2)*massMoment (j+1) := by
  have hs : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6:=by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide

structure Head4 (R : Type*) where
  h0 : R
  h1 : R
  h2 : R
  h3 : R

structure Read3 (R : Type*) where
  m : R
  n : R
  c : R

variable {R : Type*} [CommRing R]

namespace Head4

def e0 : Head4 R := ⟨1,0,0,0⟩
def e1 : Head4 R := ⟨0,1,0,0⟩
def e2 : Head4 R := ⟨0,0,1,0⟩
def e3 : Head4 R := ⟨0,0,0,1⟩

def comb (a : R) (p : Head4 R) (b : R) (q : Head4 R) : Head4 R :=
  ⟨a*p.h0+b*q.h0,a*p.h1+b*q.h1,a*p.h2+b*q.h2,a*p.h3+b*q.h3⟩

def shift (p : Head4 R) : Head4 R := ⟨0,p.h0,p.h1,p.h2⟩

/-- A head acts as a combination of the four shifted moment sequences. -/
def eval (p : Head4 R) (j : ℕ) : R :=
  p.h0*(massMoment j:R)+p.h1*(massMoment (j+1):R)+
    p.h2*(massMoment (j+2):R)+p.h3*(massMoment (j+3):R)

theorem eval_shift (p : Head4 R) (live : p.h3=0) (j : ℕ) :
    (shift p).eval j=p.eval (j+1) := by
  unfold shift eval
  rw [live]
  ring

end Head4

theorem moment_clock_shift (j k : ℕ) (h : j+k<7) :
    ((j+1:ℕ):R)*(massMoment (j+k+1):R)=
      (massMoment (j+k):R)-((k+1:ℕ):R)*(massMoment (j+k+1):R) := by
  have e:=congrArg (fun n : ℕ=>(n:R)) (massMoment_step (j+k) h)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at e ⊢
  linear_combination -e

namespace Read3

theorem eq_fields {p q : Read3 R}
    (hm : p.m=q.m) (hn : p.n=q.n) (hc : p.c=q.c) : p=q := by
  cases p
  cases q
  simp_all

def comb (a : R) (p : Read3 R) (b : R) (q : Read3 R) : Read3 R :=
  ⟨a*p.m+b*q.m,a*p.n+b*q.n,a*p.c+b*q.c⟩

end Read3

/-- Readings of I, E, C with left weights in the evaluation basis and
right weights in the shifted factorial basis, respectively. -/
def readPair (l r : Head4 R) : Read3 R :=
  ⟨l.h0*r.eval 0+l.h1*r.eval 1+l.h2*r.eval 2+l.h3*r.eval 3,
   l.h0*r.eval 1+l.h1*r.eval 2+l.h2*r.eval 3+l.h3*r.eval 4,
   l.h0*r.eval 1+2*l.h1*r.eval 2+3*l.h2*r.eval 3+4*l.h3*r.eval 4⟩

theorem read_left_comb (a : R) (p : Head4 R) (b : R) (q r : Head4 R) :
    readPair (Head4.comb a p b q) r=
      Read3.comb a (readPair p r) b (readPair q r) := by
  apply Read3.eq_fields
  all_goals
    simp only [readPair,Head4.comb,Read3.comb]
    ring

theorem read_right_comb (l : Head4 R) (a : R) (p : Head4 R) (b : R) (q : Head4 R) :
    readPair l (Head4.comb a p b q)=
      Read3.comb a (readPair l p) b (readPair l q) := by
  apply Read3.eq_fields
  all_goals
    simp only [readPair,Head4.eval,Head4.comb,Read3.comb]
    ring

def strictSlot (x : R) (p : Read3 R) : R := x*p.n-p.m

/-- The four entries are in row-major order. These are det(strict),
−polar(mass,next)+2x det(next), and polar(clock,strict). -/
def zSlots (x : R) (p q r s : Read3 R) : Vec3 R :=
  ⟨strictSlot x p*strictSlot x s-strictSlot x q*strictSlot x r,
   -(p.m*s.n+p.n*s.m-q.m*r.n-q.n*r.m)+2*x*(p.n*s.n-q.n*r.n),
   p.c*strictSlot x s+strictSlot x p*s.c-
    q.c*strictSlot x r-strictSlot x q*r.c⟩

theorem zSlots_left_comb (x a b : R) (p r q1 s1 q2 s2 : Read3 R) :
    zSlots x p (Read3.comb a q1 b q2) r (Read3.comb a s1 b s2)=
      Vec3.add (Vec3.scale a (zSlots x p q1 r s1))
        (Vec3.scale b (zSlots x p q2 r s2)) := by
  apply Vec3.eq_fields
  all_goals
    simp only [zSlots,strictSlot,Read3.comb,Vec3.add,Vec3.scale]
    ring

theorem zSlots_right_comb (x a b : R) (p q r1 s1 r2 s2 : Read3 R) :
    zSlots x p q (Read3.comb a r1 b r2) (Read3.comb a s1 b s2)=
      Vec3.add (Vec3.scale a (zSlots x p q r1 s1))
        (Vec3.scale b (zSlots x p q r2 s2)) := by
  apply Vec3.eq_fields
  all_goals
    simp only [zSlots,strictSlot,Read3.comb,Vec3.add,Vec3.scale]
    ring

theorem zSlots_left_duplicate (x : R) (p r : Read3 R) :
    zSlots x p p r r=Vec3.zero := by
  apply Vec3.eq_fields
  all_goals
    simp only [zSlots,strictSlot,Vec3.zero]
    ring

theorem zSlots_right_duplicate (x : R) (p q : Read3 R) :
    zSlots x p q p q=Vec3.zero := by
  apply Vec3.eq_fields
  all_goals
    simp only [zSlots,strictSlot,Vec3.zero]
    ring

/-- The divided middle equation is related to the original two
strict/mass gates by the exact factor x, before its cancellation. -/
theorem mixed_mass_divided (x : R) (p q r s : Read3 R) :
    p.m*strictSlot x s+strictSlot x p*s.m-
      q.m*strictSlot x r-strictSlot x q*r.m+
      2*(zSlots x p q r s).u=x*(zSlots x p q r s).v := by
  unfold zSlots strictSlot
  ring

def zRead (x : R) (l0 l1 r0 r1 : Head4 R) : Vec3 R :=
  zSlots x (readPair l0 r0) (readPair l1 r0) (readPair l0 r1) (readPair l1 r1)

theorem zRead_left_comb (x a b : R) (l0 l1 l2 r0 r1 : Head4 R) :
    zRead x l0 (Head4.comb a l1 b l2) r0 r1=
      Vec3.add (Vec3.scale a (zRead x l0 l1 r0 r1))
        (Vec3.scale b (zRead x l0 l2 r0 r1)) := by
  simp only [zRead,read_left_comb,zSlots_left_comb]

theorem zRead_right_comb (x a b : R) (l0 l1 r0 r1 r2 : Head4 R) :
    zRead x l0 l1 r0 (Head4.comb a r1 b r2)=
      Vec3.add (Vec3.scale a (zRead x l0 l1 r0 r1))
        (Vec3.scale b (zRead x l0 l1 r0 r2)) := by
  simp only [zRead,read_right_comb,zSlots_right_comb]

theorem zRead_left_duplicate (x : R) (l r0 r1 : Head4 R) :
    zRead x l l r0 r1=Vec3.zero :=
  zSlots_left_duplicate x (readPair l r0) (readPair l r1)

theorem zRead_right_duplicate (x : R) (l0 l1 r : Head4 R) :
    zRead x l0 l1 r r=Vec3.zero :=
  zSlots_right_duplicate x (readPair l0 r) (readPair l1 r)

def zColumns (x : R) (l0 ls le r0 rh rz : Head4 R) : FourCols R :=
  ⟨zRead x l0 ls r0 rh,zRead x l0 le r0 rh,
    zRead x l0 ls r0 rz,zRead x l0 le r0 rz⟩

theorem moment_kernel (x beta lam nu : R) (l0 ls le r0 rh rz : Head4 R)
    (h : zRead x l0 (Head4.comb x ls beta le) r0
      (Head4.comb lam rh nu rz)=Vec3.zero) :
    Kernel (zColumns x l0 ls le r0 rh rz) (physicalKernel x beta lam nu) := by
  simp only [zRead_left_comb,zRead_right_comb] at h
  have hu:=congrArg Vec3.u h
  have hv:=congrArg Vec3.v h
  have hw:=congrArg Vec3.w h
  simp only [Vec3.add,Vec3.scale,Vec3.zero] at hu hv hw
  constructor
  · simp only [zColumns,physicalKernel]
    linear_combination hu
  · simp only [zColumns,physicalKernel]
    linear_combination hv
  · simp only [zColumns,physicalKernel]
    linear_combination hw

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
