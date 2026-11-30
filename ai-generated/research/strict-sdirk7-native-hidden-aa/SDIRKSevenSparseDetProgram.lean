module
public import SDIRKSevenVisibleGhostExactProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

section Tape
variable {A : Type u} [Arithmetic A]

def tapeSkip {n : Nat} (p : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  if i.castSucc<p then i.castSucc else i.succ

/-- Division-free Laplace tape with correctness-preserving zero pruning.
This selects only literal known-zero entries, not guessed degrees. -/
def sparseTapeDet (zero : A→Bool) : (n : Nat)→(Fin n→Fin n→A)→A
  | 0,_ => numR 1
  | n+1,M => ghostSum (List.ofFn (fun j : Fin (n+1) =>
    if zero (M 0 j) then numR 0 else
      ((-(numR 1:A))⇈j.val)*M 0 j*sparseTapeDet zero n (fun i k=>M i.succ (tapeSkip j k))))

def tapeCoeffShift {d : Nat} (a : Fin (d+1)→A) (s j : Nat) : A :=
  if h : s≤j ∧ j≤s+d then a ⟨j-s,by omega⟩ else numR 0

def tapeSylvester {d e : Nat} (a : Fin (d+1)→A) (b : Fin (e+1)→A) : Fin (d+e)→Fin (d+e)→A :=
  fun i j=>i.addCases (fun t : Fin d=>tapeCoeffShift b t.val j.val)
      (fun t : Fin e=>tapeCoeffShift a t.val j.val)

def tapeResultant (zero : A→Bool) {d e : Nat} (a : Fin (d+1)→A) (b : Fin (e+1)→A) : A :=
  sparseTapeDet zero (d+e) (tapeSylvester a b)
end Tape

end RKResearch.Certified.MixedResidue.AAFour
end
