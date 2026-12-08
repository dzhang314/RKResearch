module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalKernel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Square-zero kernel reduction before any large ring normalization.
The two rank-one kernel legs are combined first. The left shear is
removed by alternation, and all right moment crosses are truncated
linearly before the remaining scalar equations are substituted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

def zeroLinearLeg (x c : R) : Head4 R := ⟨0,1,c*x,0⟩
def zeroLinearBase0 (w : R) : Head4 R := ⟨2*w^2,4*w,4,0⟩
def zeroLinearBase1 (w d : R) : Head4 R :=
  ⟨4*w*d+3*w^3,4*d-2*w^2,-4*w,-4⟩
def zeroLinearAlt0 (w l r : R) : Head4 R := ⟨-r,0,l*w,2*l⟩
def zeroLinearAlt1 (d l r s : R) : Head4 R := ⟨-s,3*r,l*d,0⟩

omit [CommRing R] in
theorem FourScalars.eq_fields {p q : FourScalars R}
    (h0 : p.k0=q.k0) (h1 : p.k1=q.k1) (h2 : p.k2=q.k2) (h3 : p.k3=q.k3) : p=q := by
  cases p
  cases q
  simp_all

private theorem zero_linear_left_shear (x t : R) (l m h k : Head4 R) :
    zRead x (Head4.comb 1 l t m) m h k=zRead x l m h k := by
  apply Vec3.eq_fields
  all_goals simp only [zRead,read_left_comb,zSlots,strictSlot,Read3.comb,one_mul]
  all_goals ring

private theorem zero_linear_front_base (x a b c : R) (nil : x^2=0) :
    positiveBase x (frontHead x a b)=Head4.comb 1 e0 (x*(a-1)) (zeroLinearLeg x c) := by
  apply Head4.eq_fields
  · simp only [positiveBase,frontHead,Head4.comb,Head4.shift,e0,zeroLinearLeg] <;> ring
  · simp only [positiveBase,frontHead,Head4.comb,Head4.shift,e0,zeroLinearLeg] <;> ring
  · simp only [positiveBase,frontHead,Head4.comb,Head4.shift,e0,zeroLinearLeg]
    linear_combination (b-a-c*(a-1))*nil
  · simp only [positiveBase,frontHead,Head4.comb,Head4.shift,e0,zeroLinearLeg]
    linear_combination (-b*x)*nil

private theorem zero_linear_front_alt (x a b t m c : R) (nil : x^2=0)
    (fit : a*(t+m)=m*c) :
    Head4.comb (x*t) (leftStar x a b) m (Head4.shift (frontHead x a b))=
      Head4.comb m (zeroLinearLeg x c) 0 (zeroLinearLeg x c) := by
  apply Head4.eq_fields
  · simp only [Head4.comb,leftStar,Head4.shift,frontHead,zeroLinearLeg] <;> ring
  · simp only [Head4.comb,leftStar,Head4.shift,frontHead,zeroLinearLeg] <;> ring
  · simp only [Head4.comb,leftStar,Head4.shift,frontHead,zeroLinearLeg]
    linear_combination x*fit
  · simp only [Head4.comb,leftStar,Head4.shift,frontHead,zeroLinearLeg]
    linear_combination b*(2*t+m)*nil

private theorem zero_linear_base (x w d : R) (nil : x^2=0) :
    positiveBase x ⟨2*(w+x*d)^2+3*x*(w+x*d)^3,4*(w+x*d),4,0⟩=
      Head4.comb 1 (zeroLinearBase0 w) x (zeroLinearBase1 w d) := by
  apply Head4.eq_fields
  · simp only [positiveBase,Head4.comb,Head4.shift,zeroLinearBase0,zeroLinearBase1]
    linear_combination (2*d^2+9*w^2*d+9*w*x*d^2+3*x^2*d^3)*nil
  · simp only [positiveBase,Head4.comb,Head4.shift,zeroLinearBase0,zeroLinearBase1]
    linear_combination (-4*w*d-2*x*d^2-3*(w+x*d)^3)*nil
  · simp only [positiveBase,Head4.comb,Head4.shift,zeroLinearBase0,zeroLinearBase1]
    linear_combination (-4*d)*nil
  · simp only [positiveBase,Head4.comb,Head4.shift,zeroLinearBase0,zeroLinearBase1] <;> ring

private theorem zero_linear_alt (x w d l r s : R) (nil : x^2=0) :
    Head4.comb l ⟨0,0,w+x*d,2⟩ (r+x*s) ⟨-1,3*x,0,0⟩=
      Head4.comb 1 (zeroLinearAlt0 w l r) x (zeroLinearAlt1 d l r s) := by
  apply Head4.eq_fields
  · simp only [Head4.comb,zeroLinearAlt0,zeroLinearAlt1] <;> ring
  · simp only [Head4.comb,zeroLinearAlt0,zeroLinearAlt1]
    linear_combination (3*s)*nil
  · simp only [Head4.comb,zeroLinearAlt0,zeroLinearAlt1] <;> ring
  · simp only [Head4.comb,zeroLinearAlt0,zeroLinearAlt1] <;> ring

private theorem kernel_from_combined_read (x p q l r : R) (l0 ls le r0 rh rz : Head4 R)
    (zero : zRead x l0 (Head4.comb p ls q le) r0 (Head4.comb l rh r rz)=Vec3.zero) :
    Kernel (zColumns x l0 ls le r0 rh rz) ⟨p*l,q*l,p*r,q*r⟩ := by
  simp only [zRead_left_comb,zRead_right_comb] at zero
  have u:=congrArg Vec3.u zero
  have v:=congrArg Vec3.v zero
  have w:=congrArg Vec3.w zero
  simp only [Vec3.add,Vec3.scale,Vec3.zero] at u v w
  constructor
  · simp only [zColumns]
    linear_combination u
  · simp only [zColumns]
    linear_combination v
  · simp only [zColumns]
    linear_combination w

/-- The full four-column kernel follows from a small single read
with a normalized left leg. No factor m or cofactor is cancelled. -/
theorem zero_jet_kernel_of_linear_read (x a b w d t m c l r s : R)
    (nil : x^2=0) (fit : a*(t+m)=m*c)
    (zero : zRead x e0 (zeroLinearLeg x c)
      (Head4.comb 1 (zeroLinearBase0 w) x (zeroLinearBase1 w d))
      (Head4.comb 1 (zeroLinearAlt0 w l r) x (zeroLinearAlt1 d l r s))=Vec3.zero) :
    Kernel (zeroJetScaledCols x a b (w+x*d))
      ⟨(x*t)*l,m*l,(x*t)*(r+x*s),m*(r+x*s)⟩ := by
  have z : zRead x (positiveBase x (frontHead x a b))
      (Head4.comb (x*t) (leftStar x a b) m (Head4.shift (frontHead x a b)))
      (positiveBase x ⟨2*(w+x*d)^2+3*x*(w+x*d)^3,4*(w+x*d),4,0⟩)
      (Head4.comb l ⟨0,0,w+x*d,2⟩ (r+x*s) ⟨-1,3*x,0,0⟩)=Vec3.zero := by
    rw [zero_linear_front_base x a b c nil,zero_linear_front_alt x a b t m c nil fit,
      zero_linear_base x w d nil,zero_linear_alt x w d l r s nil]
    simp only [zRead_left_comb,zero_linear_left_shear,zero,Vec3.add,Vec3.scale,Vec3.zero,mul_zero,add_zero]
  exact kernel_from_combined_read x (x*t) m l (r+x*s) _ _ _ _ _ _ z

/-- All products of first-order slots are reduced here on independent
scalar moments, before their concrete factorial values are read. -/
private theorem zero_linear_slots (x c a0 a1 a2 a3 b0 b1 b2 b3 : R) (nil : x^2=0) :
    zSlots x ⟨a0,a1,a1⟩ ⟨a1+c*x*a2,a2+c*x*a3,2*a2+3*(c*x)*a3⟩
      ⟨b0,b1,b1⟩ ⟨b1+c*x*b2,b2+c*x*b3,2*b2+3*(c*x)*b3⟩ =
      ⟨a0*b1-a1*b0+(1-c)*x*(a2*b0-a0*b2),
        a2*b0-a0*b2+x*(c*(a3*b0-a0*b3)+(2-c)*(a1*b2-a2*b1)),
        2*(a2*b0-a0*b2)+x*(3*c*(a3*b0-a0*b3)+(3-c)*(a1*b2-a2*b1))⟩ := by
  let P : Read3 R:=⟨a0,a1,a1⟩
  let Q : Read3 R:=⟨a1+c*x*a2,a2+c*x*a3,2*a2+3*(c*x)*a3⟩
  let U : Read3 R:=⟨b0,b1,b1⟩
  let V : Read3 R:=⟨b1+c*x*b2,b2+c*x*b3,2*b2+3*(c*x)*b3⟩
  change zSlots x P Q U V=_
  have hp : strictSlot x P=x*a1-a0:=rfl
  have hu : strictSlot x U=x*b1-b0:=rfl
  have hq : strictSlot x Q=(1-c)*x*a2-a1 := by
    simp only [strictSlot,Q]
    linear_combination c*a3*nil
  have hv : strictSlot x V=(1-c)*x*b2-b1 := by
    simp only [strictSlot,V]
    linear_combination c*b3*nil
  apply Vec3.eq_fields
  · simp only [zSlots,hp,hq,hu,hv]
    linear_combination (1-c)*(a1*b2-a2*b1)*nil
  · simp only [zSlots,P,Q,U,V]
    linear_combination 2*c*(a1*b3-a3*b1)*nil
  · simp only [zSlots,hp,hq,hu,hv]
    dsimp only [P,Q,U,V]
    linear_combination 3*c*(a1*b3-a3*b1)*nil

def zeroLinearCross (h k : Head4 R) (i j : ℕ) : R :=
  h.eval i*k.eval j-h.eval j*k.eval i

def zeroLinearTangent (h0 h1 k0 k1 : Head4 R) (i j : ℕ) : R :=
  zeroLinearCross h1 k0 i j+zeroLinearCross h0 k1 i j

def zeroLinearReadValue (x c : R) (h0 h1 k0 k1 : Head4 R) : Vec3 R :=
  let D:=zeroLinearCross h0 k0
  let J:=zeroLinearTangent h0 h1 k0 k1
  ⟨D 0 1+x*(J 0 1+(1-c)*D 2 0),
   D 2 0+x*(J 2 0+c*D 3 0+(2-c)*D 1 2),
   2*D 2 0+x*(2*J 2 0+3*c*D 3 0+(3-c)*D 1 2)⟩

private theorem zero_linear_moment_read (x c : R) (h k : Head4 R) (nil : x^2=0) :
    zRead x e0 (zeroLinearLeg x c) h k =
      ⟨zeroLinearCross h k 0 1+(1-c)*x*zeroLinearCross h k 2 0,
        zeroLinearCross h k 2 0+x*(c*zeroLinearCross h k 3 0+(2-c)*zeroLinearCross h k 1 2),
        2*zeroLinearCross h k 2 0+x*(3*c*zeroLinearCross h k 3 0+(3-c)*zeroLinearCross h k 1 2)⟩ := by
  have left (r : Head4 R) : readPair e0 r=⟨r.eval 0,r.eval 1,r.eval 1⟩ := by
    apply Read3.eq_fields
    all_goals simp only [readPair,e0,one_mul,zero_mul,mul_zero,zero_add,add_zero]
  have right (r : Head4 R) : readPair (zeroLinearLeg x c) r=
      ⟨r.eval 1+c*x*r.eval 2,r.eval 2+c*x*r.eval 3,2*r.eval 2+3*(c*x)*r.eval 3⟩ := by
    apply Read3.eq_fields
    all_goals simp only [readPair,zeroLinearLeg,one_mul,zero_mul,mul_zero,mul_one,zero_add,add_zero]
  simpa only [zRead,left,right,zeroLinearCross] using
    zero_linear_slots x c (h.eval 0) (h.eval 1) (h.eval 2) (h.eval 3)
      (k.eval 0) (k.eval 1) (k.eval 2) (k.eval 3) nil

private theorem zero_linear_cross (x : R) (h0 h1 k0 k1 : Head4 R) (i j : ℕ)
    (nil : x^2=0) :
    zeroLinearCross (Head4.comb 1 h0 x h1) (Head4.comb 1 k0 x k1) i j=
      zeroLinearCross h0 k0 i j+x*zeroLinearTangent h0 h1 k0 k1 i j := by
  simp only [zeroLinearTangent,zeroLinearCross,Head4.eval_comb,one_mul]
  linear_combination (h1.eval i*k1.eval j-h1.eval j*k1.eval i)*nil

/-- Only the displayed first-order cross values remain. The
coefficient heads are arbitrary; no root or unit relation is used. -/
theorem zero_jet_read_truncated (x c : R) (h0 h1 k0 k1 : Head4 R) (nil : x^2=0) :
    zRead x e0 (zeroLinearLeg x c) (Head4.comb 1 h0 x h1) (Head4.comb 1 k0 x k1)=
      zeroLinearReadValue x c h0 h1 k0 k1 := by
  rw [zero_linear_moment_read x c _ _ nil]
  have read (i j : ℕ) := zero_linear_cross x h0 h1 k0 k1 i j nil
  simp only [read,zeroLinearReadValue]
  apply Vec3.eq_fields
  · dsimp only
    linear_combination (1-c)*zeroLinearTangent h0 h1 k0 k1 2 0*nil
  · dsimp only
    linear_combination (c*zeroLinearTangent h0 h1 k0 k1 3 0+
      (2-c)*zeroLinearTangent h0 h1 k0 k1 1 2)*nil
  · dsimp only
    linear_combination (3*c*zeroLinearTangent h0 h1 k0 k1 3 0+
      (3-c)*zeroLinearTangent h0 h1 k0 k1 1 2)*nil

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
