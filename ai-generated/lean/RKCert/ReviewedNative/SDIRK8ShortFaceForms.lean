module

public import RKCert.ReviewedNative.SDIRK8TwoHeadTraceReversal
public import RKCert.ReviewedNative.SDIRK8QuadraticEndProfile
public import RKCert.ReviewedNative.SDIRK8LostCombinationRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open ShiftedWords FiveFlag Accelerated CubicReads QuadraticKernel LostHead
variable {K : Type*} [Field K] [CharZero K]

/-- The true quadratic head expressed directly in the three scalar
models of the remaining word, in the ordinary power basis. -/
theorem three_reads (g x : K) (w : List (Option K)) :
    80640*front g (g*x) w=g^3*((profile g x).a*(40320*model (w.map (markCode g)) 1)+
      (profile g x).b*(40320*model (w.map (markCode g)) 2)+
      (profile g x).c*(40320*model (w.map (markCode g)) 3)) := by
  norm_num [front,oneRead,frontMark,twiceHop,slope,feedCoefficient,model,profile]
  ring

def readWord (long : Bool) (g u : K) : ℕ→List (Option K)
  | 0=>flagWord long none none none
  | 1=>flagWord long none (some (1-g-2*u)) (some (1-g-u))
  | 2=>flagWord long (some 0) none none
  | 3=>flagWord long (some 0) (some (1-g-2*u)) (some (1-g-u))
  | 4=>shorter none none
  | _=>shorter (some (1-g-2*u)) (some (1-g-u))

def formWith {T : Type*} (mul sub : T→T→T) (p : ℕ→T) :=
  sub (mul (p 2) (sub (mul (p 0) (p 5)) (mul (p 1) (p 7))))
    (mul (sub (mul (p 0) (p 4)) (mul (p 1) (p 6))) (p 3))

def form {R : Type*} [CommRing R] (p : ℕ→R) := formWith (·*·) (·-·) p

abbrev Chart := ℕ→ℕ→IntegerPolyRootReplay.ZP
def input (P : Chart) (g y : K) (i : ℕ) := hor4 y (values g (P i))

structure Fits (long : Bool) (g t u y : K) (P : Chart) : Prop where
  den : 161280*rawD g t u=g^6*input P g y 0
  num : 161280*rawA long g t u=g^6*input P g y 1
  rd : ∀i : Fin 6,80640*front g t (readWord long g u i)=g^3*input P g y (2+i.val)

omit [CharZero K] in
theorem lift_gate (long : Bool) {g t u y : K} (ng : g≠0) (P : Chart) (q : Fits long g t u y P)
    (z : localFlag long g t u=0) : form (input P g y)=0 := by
  let p:=input P g y
  let r (i : ℕ):=front g t (readWord long g u i)
  have dz:=q.den
  have az:=q.num
  have col (i : ℕ) (h : i<6) : 80640*r i=g^3*p (2+i):=q.rd ⟨i,h⟩
  have eqn : g^12*form p=161280*80640^2*localFlag long g t u := by
    calc
      _=(g^3*p 2)*(g^6*p 0*(g^3*p 5)-g^6*p 1*(g^3*p 7))-
        (g^6*p 0*(g^3*p 4)-g^6*p 1*(g^3*p 6))*(g^3*p 3):=by unfold form formWith;ring
      _=(80640*r 0)*(161280*rawD g t u*(80640*r 3)-161280*rawA long g t u*(80640*r 5))-
        (161280*rawD g t u*(80640*r 2)-161280*rawA long g t u*(80640*r 4))*(80640*r 1):=by
        change 161280*rawD g t u=g^6*p 0 at dz
        change 161280*rawA long g t u=g^6*p 1 at az
        rw [dz,az,col 0 (by decide),col 1 (by decide),col 2 (by decide),col 3 (by decide),col 4 (by decide),col 5 (by decide)]
      _=161280*80640^2*localFlag long g t u:=by
        change _=161280*80640^2*(r 0*(rawD g t u*r 3-rawA long g t u*r 5)-
          (rawD g t u*r 2-rawA long g t u*r 4)*r 1)
        ring
  rw [z,mul_zero] at eqn
  exact (mul_eq_zero.mp eqn).resolve_left (pow_ne_zero 12 ng)

end RKResearch.Certified.Graded.DepthEight.ShortFace
