module

public import RKCert.ReviewedNative.MarkedMomentRecovery
public import RKCert.ReviewedNative.MarkedSquareMassClearing
import Mathlib.Tactic.Ring

@[expose] public section

/-! Three known early marks leave six unknown weighted marks. Their six
moments determine them even if one or more output masses are zero. The two
centered squares below retain all five late mass factors. -/
namespace RKResearch.Certified.MarkedQuadrature.NineFit
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def late : Finset (Fin 9) := {4,5,6,7,8}

def affine (u d : Fin 9→K) (t : K) : Fin 9→K:=fun i=>u i+t*d i

/-- A candidate affine fit, before any physical weights are substituted. -/
structure Calibration (a : Fin 9) (c e u d m n : Fin 9→K) : Prop where
  massBase : ∀k≤8,moment u c k=(1:K)/((k+1:ℕ):K)
  massSlope : ∀k≤8,moment d c k=if k=8 then 1 else 0
  markBase : ∀k≤5,moment m c k=0
  markSlope : ∀k≤5,moment n c k=0
  earlyBase : ∀i,i≠a→i∉late→m i=e i*u i
  earlySlope : ∀i,i≠a→i∉late→n i=e i*d i

/-- These equations are valid for the actual eighth-moment residual, which
must not be assumed zero. Only the retained abscissae have to be distinct. -/
theorem original_affine {a : Fin 9} {c e u d m n w h v : Fin 9→K}
    (pay : Merged w h v c) (cal : Calibration a c e u d m n) (apart : Function.Injective c)
    (known : ∀i,i≠a→i∉late→h i=e i*w i) :
    let t:=moment w c 8-(1:K)/9
    w=affine u d t ∧ h=affine m n t := by
  let t:=moment w c 8-(1:K)/9
  have W : w=affine u d t:=pay.fit_nine_weights apart u d cal.massBase cal.massSlope
  refine ⟨W,?_⟩
  apply fit_on_support (n:=5) (insert a late) ((Finset.card_insert_le a late).trans (by decide)) _ _ _
    (fun _ _ _ _ eq=>apart eq)
  · intro i hi
    have ne : i≠a:=fun e=>hi (Finset.mem_insert.mpr (Or.inl e))
    have out : i∉late:=fun e=>hi (Finset.mem_insert.mpr (Or.inr e))
    change h i=m i+t*n i
    rw [known i ne out,congrFun W i,cal.earlyBase i ne out,cal.earlySlope i ne out]
    unfold affine
    ring
  · intro k hk
    rw [pay.marked k hk]
    change 0=moment (fun i=>m i+t*n i) c k
    rw [affine_moment,cal.markBase k hk,cal.markSlope k hk,mul_zero,add_zero]

theorem two_original_squares {a : Fin 9} {c e u d m n w h v : Fin 9→K}
    (pay : Merged w h v c) (cal : Calibration a c e u d m n) (apart : Function.Injective c)
    (known : ∀i,i≠a→i∉late→h i=e i*w i)
    (early : ∀i,i≠a→i∉late→v i=e i^2*w i) (single : ∀i∈late,w i*v i=h i^2) :
    ∃t : K,t=moment w c 8-(1:K)/9 ∧ ∀k≤2,squareTerms late a c e (affine u d t) (affine m n t) k=0 := by
  obtain ⟨W,H⟩:=original_affine pay cal apart known
  refine ⟨_,rfl,?_⟩
  intro k hk
  exact (congrArg₂ (fun f l=>squareTerms late a c e f l k) W H).symm.trans
    (cleared_center late a c e w h v k (pay.center_square (c a) k hk) early single)

end RKResearch.Certified.MarkedQuadrature.NineFit
