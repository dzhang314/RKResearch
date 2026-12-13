module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortSuffixBudgets
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read the literal three ordinary rows from a common two-mark
suffix. E prepends slot 5; O appends the stock hop. Only the same
six initial signed head positions are needed by either read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open ArchiveQ0 (readTerminal a0 a1 a2)
open IntegralWord (mass)
open VerticalCenter2Suffix (omitThree ordinaryPair firstMark secondMark readSuffix suffixWord
  archive_word_shared_suffix signed_append_terminal)

variable {R : Type*} [CommRing R]

def quadraticI3FinishOpeningsAt (a b : Pair R) (T : ℕ→R) (j : ℕ) : R :=
  ((j+1:ℕ):R)*((j+2:ℕ):R)*a.z*b.z*T (j+2)-
    ((j+1:ℕ):R)*(a.z*b.x+a.x*b.z)*T (j+1)+a.x*b.x*T j

theorem quadratic_I3_finish_openings_at (g : R) (a b : Pair R) (w : List (Option (Pair R)))
    (T : ℕ→R) (j : ℕ) :
    readTerminal g (some a::some b::w) T j=
      quadraticI3FinishOpeningsAt a b (readTerminal g w T) j := by
  simp [readTerminal,quadraticI3FinishOpeningsAt] <;> ring

private theorem i3_signed_finish_openings (g v : R) (p : Fin 6→Pair R) (i : Fin 3)
    (w : List (Option (Pair R))) (j : ℕ) :
    signedArchiveFlow g v (archivePairWord p (omitThree i)++w) j=
      quadraticI3FinishOpeningsAt (p (firstMark i)) (p (secondMark i))
        (readSuffix g p (signedArchiveFlow g v w)) j := by
  rw [signed_append_terminal,archive_word_shared_suffix]
  exact quadratic_I3_finish_openings_at g _ _ (suffixWord p) _ j

def quadraticI3SharedE (p : Fin 6→Pair R) (S : Fin 3→R) (T : ℕ→R) (i : Fin 3) : R :=
  let F:=quadraticI3FinishOpeningsAt (p (firstMark i)) (p (secondMark i)) (quadraticI3SuffixHead S T)
  (p 5).z*F 1-(p 5).x*F 0

def quadraticI3SharedO (g : R) (p : Fin 6→Pair R) (S : Fin 3→R) (T : ℕ→R) (i : Fin 3) : R :=
  let x:=ordinaryPair p i
  let H:=fun j=>T (j+1)-g*T j
  (x.x*(p 5).z-x.z*(p 5).x)*
    quadraticI3FinishOpeningsAt (p (firstMark i)) (p (secondMark i)) (quadraticI3SuffixHead S H) 0

theorem quadratic_I3_ordinary_eo_from_suffix (g v : R) (p : Fin 6→Pair R) (S : Fin 3→R)
    (fit : ∀ (T : ℕ→R) (j : ℕ),readSuffix g p T j=quadraticI3SuffixHead S T j)
    (i : Fin 3) :
    archiveDividedE g v p (omitThree i)=quadraticI3SharedE p S (signedArchiveFlow g v []) i ∧
    archiveParameterO g v p (omitThree i)=quadraticI3SharedO g p S (signedArchiveFlow g v []) i := by
  have read (T : ℕ→R) : readSuffix g p T=quadraticI3SuffixHead S T := funext (fit T)
  have simple (j : ℕ) :
      signedArchiveFlow g v (archivePairWord p (omitThree i)) j=
        quadraticI3FinishOpeningsAt (p (firstMark i)) (p (secondMark i))
          (quadraticI3SuffixHead S (signedArchiveFlow g v [])) j := by
    simpa only [List.append_nil,read] using i3_signed_finish_openings g v p i [] j
  have hop : signedArchiveFlow g v [none]=fun j=>signedArchiveFlow g v [] (j+1)-g*signedArchiveFlow g v [] j :=
    funext (Moment.signed_prefix_hop g v [])
  constructor
  · simp only [archiveDividedE,Moment.signed_prefix_mark,Nat.zero_add,Nat.cast_one,one_mul,simple,quadraticI3SharedE]
  · simp only [archiveParameterO,i3_signed_finish_openings,read,hop,quadraticI3SharedO,ordinaryPair]

def quadraticI3ShortTerminalHead (g v : R) (j : ℕ) : R :=
  a0 g v*(mass (j+1):R)+a1 g v*(mass (j+2):R)+a2 v*(mass (j+3):R)

theorem quadratic_I3_short_terminal_head (g v : R) (j : ℕ) (bound : j≤5) :
    signedArchiveFlow g v [] j=quadraticI3ShortTerminalHead g v j := by
  rw [signed_archive_head_basis g v j (by omega)]
  simp only [quadraticI3ShortTerminalHead,a0,a1,a2] <;> ring

private theorem i3_shared_suffix_head_congr (S : Fin 3→R) (T T' : ℕ→R) (j : ℕ)
    (eq : ∀ k≤j+2,T k=T' k) :
    quadraticI3SuffixHead S T j=quadraticI3SuffixHead S T' j := by
  simp only [quadraticI3SuffixHead,eq (j+2) (by omega),eq (j+1) (by omega),eq j (by omega)]

private theorem i3_shared_opening_head_congr (a b : Pair R) (T T' : ℕ→R) (j : ℕ)
    (eq : ∀ k≤j+2,T k=T' k) :
    quadraticI3FinishOpeningsAt a b T j=quadraticI3FinishOpeningsAt a b T' j := by
  simp only [quadraticI3FinishOpeningsAt,eq (j+2) (by omega),eq (j+1) (by omega),eq j (by omega)]

theorem quadratic_I3_shared_eo_uses_six_head_values (g : R) (p : Fin 6→Pair R)
    (S : Fin 3→R) (T T' : ℕ→R) (eq : ∀ j≤5,T j=T' j) (i : Fin 3) :
    quadraticI3SharedE p S T i=quadraticI3SharedE p S T' i ∧
    quadraticI3SharedO g p S T i=quadraticI3SharedO g p S T' i := by
  have hE (j : ℕ) (bound : j≤1) :
      quadraticI3FinishOpeningsAt (p (firstMark i)) (p (secondMark i)) (quadraticI3SuffixHead S T) j=
        quadraticI3FinishOpeningsAt (p (firstMark i)) (p (secondMark i)) (quadraticI3SuffixHead S T') j := by
    apply i3_shared_opening_head_congr
    intro k hk
    apply i3_shared_suffix_head_congr
    intro l hl
    exact eq l (by omega)
  have hO : quadraticI3FinishOpeningsAt (p (firstMark i)) (p (secondMark i))
      (quadraticI3SuffixHead S (fun j=>T (j+1)-g*T j)) 0=
      quadraticI3FinishOpeningsAt (p (firstMark i)) (p (secondMark i))
        (quadraticI3SuffixHead S (fun j=>T' (j+1)-g*T' j)) 0 := by
    apply i3_shared_opening_head_congr
    intro k hk
    apply i3_shared_suffix_head_congr
    intro l hl
    rw [eq (l+1) (by omega),eq l (by omega)]
  constructor
  · simp only [quadraticI3SharedE,hE 0 (by decide),hE 1 (by decide)]
  · simp only [quadraticI3SharedO,hO]

theorem quadratic_I3_ordinary_az_from_six_head_values (g v : R) (a : Fin 3→R)
    (p : Fin 6→Pair R) (n S : Fin 3→R) (T : ℕ→R)
    (suffix : ∀ (F : ℕ→R) (j : ℕ),readSuffix g p F j=quadraticI3SuffixHead S F j)
    (head : ∀ j≤5,quadraticI3ShortTerminalHead g v j=T j) (i : Fin 3) :
    let x:=ordinaryPair p i
    let E:=quadraticI3SharedE p S T i
    let O:=quadraticI3SharedO g p S T i
    quadraticI3ShortA g v a p n i=
      archiveForwardP a (n i) x.z*archiveDividedBE v (g*x.z) (x.z-x.x) E O ∧
    quadraticI3ShortZ g v p i=archiveDividedZE v (g*x.z) (x.z-x.x) E O := by
  have eq (j : ℕ) (h : j≤5) : signedArchiveFlow g v [] j=T j :=
    (quadratic_I3_short_terminal_head g v j h).trans (head j h)
  obtain ⟨E,O⟩:=quadratic_I3_ordinary_eo_from_suffix g v p S suffix i
  obtain ⟨e,o⟩:=quadratic_I3_shared_eo_uses_six_head_values g p S (signedArchiveFlow g v []) T eq i
  constructor
  · simp only [quadraticI3ShortA,quadraticI3ShortB,E,O,e,o]
  · simp only [quadraticI3ShortZ,E,O,e,o]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
