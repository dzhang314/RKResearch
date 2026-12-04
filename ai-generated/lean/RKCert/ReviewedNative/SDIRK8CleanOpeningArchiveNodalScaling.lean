module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveParameters
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Ring-level scaling of the two nodal words when the four later
clock pairs are multiplied by the same factor. All six homogeneous
factors remain in each word, even if the common factor vanishes. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open IntegralWord SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

def archiveScalePair (h : R) (p : Pair R) : Pair R := ⟨h*p.x,h*p.z⟩

def archiveCoordinateFactor (h : R) (j : Fin 6) : R := if j.val<2 then 1 else h

def archiveRescaleDeck (h : R) (p : Fin 6→Pair R) : Fin 6→Pair R :=
  fun j=>archiveScalePair (archiveCoordinateFactor h j) (p j)

private def archiveInteriorIndices : Fin 4→List (Fin 6)
  | 0=>[1,2,3,4]
  | 1=>[0,2,3,4]
  | 2=>[0,1,3,4]
  | _=>[0,1,2,4]

omit [CommRing R] in
private theorem archive_pair_word_indices (p : Fin 6→Pair R) (i : Fin 4) :
    archivePairWord p i=(archiveInteriorIndices i).map (fun j=>some (p j)) := by
  fin_cases i <;> rfl

theorem archive_flow_scale_prefix {ι : Type*} (g : R) (ids : List ι)
    (tail : List (Option (Pair R))) (p : ι→Pair R) (w : ι→R) (j : ℕ) :
    flow g ((ids.map fun i=>some (archiveScalePair (w i) (p i)))++tail) j=
      (ids.map w).prod*flow g ((ids.map fun i=>some (p i))++tail) j := by
  induction ids generalizing j with
  | nil => simp only [List.map_nil,List.nil_append,List.prod_nil,one_mul]
  | cons i ids ih =>
    simp only [List.map_cons,List.cons_append,List.prod_cons,flow]
    rw [ih (j+1),ih j]
    simp only [archiveScalePair]
    ring

theorem archive_signed_flow_scale_prefix {ι : Type*} (g v : R) (ids : List ι)
    (tail : List (Option (Pair R))) (p : ι→Pair R) (w : ι→R) (j : ℕ) :
    signedArchiveFlow g v ((ids.map fun i=>some (archiveScalePair (w i) (p i)))++tail) j=
      (ids.map w).prod*signedArchiveFlow g v ((ids.map fun i=>some (p i))++tail) j := by
  simp only [signedArchiveFlow,List.append_assoc,archive_flow_scale_prefix]
  ring

private theorem archive_nodal_factor (h : R) (i : Fin 4) :
    archiveCoordinateFactor h (archiveOpeningIndex i)*
      (archiveCoordinateFactor h 5*((archiveInteriorIndices i).map (archiveCoordinateFactor h)).prod)=h^4 := by
  fin_cases i <;> norm_num [archiveInteriorIndices,archiveOpeningIndex,archiveCoordinateFactor] <;> ring

theorem archive_parameter_E_guard (g v h : R) (p : Fin 6→Pair R) (i : Fin 4) :
    archiveParameterE g v (archiveRescaleDeck h p) i=h^4*archiveParameterE g v p i := by
  let ids:=archiveInteriorIndices i
  let d:=archiveOpeningIndex i
  let w:=archiveCoordinateFactor h
  have mult : w d*(w 5*(ids.map w).prod)=h^4:=archive_nodal_factor h i
  have paid:=archive_signed_flow_scale_prefix g v (5::ids) [] p w 0
  simp only [List.map_cons,List.append_nil,List.prod_cons] at paid
  unfold archiveParameterE
  rw [archive_pair_word_indices,archive_pair_word_indices]
  change g*(w d*(p d).z)*signedArchiveFlow g v
      (some (archiveScalePair (w 5) (p 5))::ids.map (fun j=>some (archiveScalePair (w j) (p j)))) 0=
    h^4*(g*(p d).z*signedArchiveFlow g v (some (p 5)::ids.map (fun j=>some (p j))) 0)
  rw [paid,←mult]
  ring

theorem archive_parameter_O_guard (g v h : R) (p : Fin 6→Pair R) (i : Fin 4) :
    archiveParameterO g v (archiveRescaleDeck h p) i=h^4*archiveParameterO g v p i := by
  let ids:=archiveInteriorIndices i
  let d:=archiveOpeningIndex i
  let w:=archiveCoordinateFactor h
  have mult : w d*(w 5*(ids.map w).prod)=h^4:=archive_nodal_factor h i
  have paid:=archive_signed_flow_scale_prefix g v ids [none] p w 0
  unfold archiveParameterO
  rw [archive_pair_word_indices,archive_pair_word_indices]
  change ((w d*(p d).x)*(w 5*(p 5).z)-(w d*(p d).z)*(w 5*(p 5).x))*
      signedArchiveFlow g v ((ids.map fun j=>some (archiveScalePair (w j) (p j)))++[none]) 0=
    h^4*(((p d).x*(p 5).z-(p d).z*(p 5).x)*
      signedArchiveFlow g v ((ids.map fun j=>some (p j))++[none]) 0)
  rw [paid,←mult]
  ring

theorem archive_parameter_forward_scale (g v k : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 4) :
    archiveParameterRow g v (fun j=>k*a j) (k*ε) p rho i=
      fun j=>k*archiveParameterRow g v a ε p rho i j := by
  funext j
  by_cases fourth : i=3
  · fin_cases j <;> simp [archiveParameterRow,fourth,archiveFifthNumerator,archiveForwardP,
      archiveForwardT] <;> ring
  · fin_cases j <;> simp [archiveParameterRow,fourth,archiveForwardP] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
