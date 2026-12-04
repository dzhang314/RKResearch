module

public import RKCert.ReviewedNative.GradedFiveStageRestriction
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalSquareLaw
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Uniformly transport the ordinary and signed four-column commutator and
squared defect through restriction to a live closed five-stage prefix. -/
namespace RKResearch.Certified.Graded.FiveCoordinate.Local
open CausalFour
open scoped Matrix
variable {I K : Type*} [Field K]

abbrev Op (I K : Type*) [Field K] := (I→K)→ₗ[K](I→K)

def inputs (N C : Op I K) (z : I→K) : Fin 4→I→K := ![z,C z,C (C z),N (N z)]
def comm (J C : Op I K) (v : I→K) := C (J v)-J (C v)-J (J v)
def second (J C : Op I K) (z : I→K) := (2:K) • J (C z)-C (C z)

def rawMatrix (J N C : Op I K) (z : I→K) (q : Fin 5→I) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of (fun i j=>Fin.lastCases ((second J C z (q i)/z (q i))^2)
    (fun k=>comm J C (inputs N C z k) (q i)/z (q i)) j)

def localMatrix (g : K) (N : Matrix (Fin 5) (Fin 5) K) (c : Fin 5→K) : Matrix (Fin 5) (Fin 5) K :=
  rawMatrix (mat N+g • LinearMap.id) (mat N) (diag c) 1 id

variable [Fintype I] {M : Op I K} {p : Fin 10→I}

theorem transport (T : Chain M p) (J C : Op I K) (g : K) (z c : I→K)
    (live : ∀i,z (firstFive p i)≠0) (full : ∀v,J v=M v+g • v) (clocks : ∀v,C v=c*v) :
    rawMatrix J M C z (firstFive p)=localMatrix g (T.prefixMatrix z) (fun i=>c (firstFive p i)):=by
  let S:=sampleFive p z
  let N:=mat (T.prefixMatrix z)
  let H:=diag (fun i=>c (firstFive p i))
  let A:=N+g • LinearMap.id
  have it (v : I→K) : S (M v)=N (S v):=T.normalized_step z live v
  have im (v : I→K) : S (C v)=H (S v):=by rw [clocks];exact CausalFour.normalized_clock z c v
  have ij (v : I→K) : S (J v)=A (S v):=by rw [full,map_add,map_smul,it];rfl
  have one : S z=1:=normalized_seed z live
  have ins (k : Fin 4) : S (inputs M C z k)=inputs N H 1 k:=by
    fin_cases k
    · exact one
    · change S (C z)=H 1;rw [im,one]
    · change S (C (C z))=H (H 1);rw [im,im,one]
    · change S (M (M z))=N (N 1);rw [it,it,one]
  have commutator (k : Fin 4) : S (comm J C (inputs M C z k))=comm A H (inputs N H 1 k):=by
    simp only [comm,map_sub,im,ij,ins]
  have defeq : S (second J C z)=second A H 1:=by
    simp only [second,map_sub,map_smul,im,ij,one]
  ext i j
  refine Fin.lastCases ?_ (fun k=>?_) j
  · change (S (second J C z) i)^2=(second A H 1 i/1)^2
    rw [defeq,div_one]
  · simp only [localMatrix,rawMatrix,Matrix.of_apply,Fin.lastCases_castSucc]
    change S (comm J C (inputs M C z k)) i=comm A H (inputs N H 1 k) i/1
    rw [commutator,div_one]

end RKResearch.Certified.Graded.FiveCoordinate.Local
