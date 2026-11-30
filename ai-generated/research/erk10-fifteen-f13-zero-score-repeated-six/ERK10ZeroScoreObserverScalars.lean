module

public import Init

/-! Exact undivided anchor reads for a real unscored physical row.
The score-zero row is not used as a divisor or a reason to zero its defects. -/

@[expose] public section
namespace RKCert.ERK10ZeroScoreObserverScalars

theorem zero_nominal_column (y : Int) (j : Nat) : (0:Int)*y^j=0 := by simp

/-- At the first active score-zero receiver, the only positive nominal
donor label is a, with total normalized tap s. The equations do not divide
by the receiver's score and also hold when its physical clock differs. -/
theorem zero_receiver_anchor (a s qA : Int)
    (h : 2*qA = -(a*a)) :
    let q := a*s
    let v := qA*s
    2*v = -a*q ∧ (a*a)*s=a*q ∧ ((a*a)*a)*s=(a*a)*q :=
  by
    dsimp
    refine ⟨?_, ?_, ?_⟩
    · calc
        2 * (qA*s) = (2*qA)*s := by rw [Int.mul_assoc]
        _ = (-(a*a))*s := by rw [h]
        _ = ((-a)*a)*s := by
          have e : -(a*a) = (-a)*a := (Int.neg_mul a a).symm
          rw [e]
        _ = -a*(a*s) := by rw [Int.mul_assoc]
    · rw [Int.mul_assoc]
    · rw [Int.mul_assoc]

/-- Fraction-cleared same-clock anchor for the two ratios G'/v=-2/3
and J'/v=-a at a real zero-score b=a copy. -/
theorem zero_same_clock_corrected (a q v m2 m3 G3 J2 : Int)
    (hv : 2*v=-(a*q)) (hm2 : m2=a*q) (hm3 : m3=(a*a)*q)
    (hg : G3=3*m2-2*a*q) (hj : J2=2*m3-(a*a)*q) :
    G3 = -2*v ∧ J2 = -a*(2*v) := by
  constructor
  · rw [hg,hm2,Int.mul_assoc]
    omega
  · calc
      J2 = (a*a)*q := by
        rw [hj,hm3]
        omega
      _ = a*(a*q) := by rw [Int.mul_assoc]
      _ = -a*(2*v) := by
        rw [hv,Int.neg_mul,Int.mul_neg,Int.neg_neg]

/-- A singleton-like equal normalized q at one live and one zero column is
not silently treated as zero weighted q. The unscored copy is raw, with
reference denominator 1, so the pooled condition is w*q_live+q_zero=0. -/
theorem unscored_pair_pool_residue (w qLive qZero : Int)
    (h : (w*qLive+qZero)%13=0) :
    qZero%13=(-w*qLive)%13 := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have q : qZero - (-w*qLive) = w*qLive+qZero := by
    rw [Int.neg_mul]
    omega
  rw [q]
  exact h

/-- The two raw coefficients in a forward cubic column equation remain
independent of how one labels a physically unscored row. Its reference
scale is 1, rather than the actual score 0. -/
def portP (u v x : Int) : Int := x^3+u*x^2+v*x

theorem raw_unscored_forward_port (u v x a : Int) :
    (1:Int)*a*portP u v x = a*portP u v x := by simp

def visibleOrdinary : List Int := [3,4,7,10,11]
def firstCleanCubicContacts : List (Int × Int × Int) :=
  visibleOrdinary.flatMap fun a =>
    (visibleOrdinary.filter fun b => a < b).flatMap fun b =>
      ((visibleOrdinary.filter fun c =>
        c != a && c != b && (3*c*c-4*(a+b)*c+6*a*b)%13==0
      ).map fun c => (a,b,c))

theorem clean_two_donor_clock_triples :
    firstCleanCubicContacts = [(3,7,10),(4,10,11),(7,11,3)] := by decide +kernel

end RKCert.ERK10ZeroScoreObserverScalars
#print axioms RKCert.ERK10ZeroScoreObserverScalars.zero_nominal_column
#print axioms RKCert.ERK10ZeroScoreObserverScalars.zero_receiver_anchor
#print axioms RKCert.ERK10ZeroScoreObserverScalars.zero_same_clock_corrected
#print axioms RKCert.ERK10ZeroScoreObserverScalars.unscored_pair_pool_residue
#print axioms RKCert.ERK10ZeroScoreObserverScalars.raw_unscored_forward_port
#print axioms RKCert.ERK10ZeroScoreObserverScalars.clean_two_donor_clock_triples
