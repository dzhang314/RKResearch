module

public import RKCert.ReviewedNative.SDIRK8PrimitiveAPairChainData
public import AuditSDIRK8PrimitiveASquare

@[expose] public section

/-! Two linear combinations and the first actual centered-a product. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveAPairChain

open IntegerPolyRootReplay IntegerPolyRootReplay.PackedResidueProduct
open IntegerPolyRootReplay.ScaledResidueChain

local instance (P : ZP) (env : List Value) (ops : List Op) (rows : List Row) :
    Decidable (traceOK P env ops rows) :=
  traceDecide P env ops rows

def fixedIndex (late : Bool) : Nat := if late then 4 else 1

def fixedLeaf (late : Bool) : Value :=
  let a : Int := 26 * Int.ofNat (fixedIndex late)
  ⟨(Int.ofNat (IntegerGuard.D / 13))^2, [a^2, -2*a, 1] ++ List.replicate 25 0⟩

def variableLeaf : Value :=
  ⟨PrimitiveASquare.inputContent * PrimitiveASquare.inputContent *
      PrimitiveASquare.localContent, PrimitiveASquare.primitiveSquare⟩

def seeds : List Value := [fixedLeaf false, fixedLeaf true, variableLeaf]

/-- Guarded program: data supplies only residues and witnesses, not references. -/
def program : List Op := [.lin 0 2 1 (-1), .lin 1 2 1 (-1), .mul 3 4]

def productWitness : Witness := .mul 1280 productContent productQuotient

def rows : List Row :=
  [⟨leftOut, leftWitness⟩, ⟨rightOut, rightWitness⟩, ⟨pairOut, productWitness⟩]

-- Both fixed leaves are only quadratic polynomials in the selector.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem fixed_reassembles (late : Bool) :
    scale (fixedLeaf late).content (fixedLeaf late).residue =
      CenterAProduct.fixedSquare (fixedIndex late) ++ List.replicate 25 0 := by
  cases late <;> decide +kernel

private theorem eval_pad {K : Type*} [CommRing K] (x : K) (n : Nat) (p : ZP) :
    eval (p ++ List.replicate n 0) x = eval p x := by
  have hz : eval (List.replicate n 0) x = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, eval, Int.cast_zero, ih, mul_zero, add_zero]
  induction p with
  | nil => simpa only [List.nil_append, eval] using hz
  | cons a p ih => simp only [List.cons_append, eval, ih]

private theorem fixed_read {K : Type*} [CommRing K] (late : Bool) (x : K) :
    (fixedLeaf late).read x = (eval (CenterAProduct.fixedCenter (fixedIndex late)) x)^2 := by
  rw [Value.read, fixed_reassembles, eval_pad, CenterAProduct.fixedSquare, eval_mul, pow_two]

private theorem variable_read {K : Type*} [CommRing K] {x : K} (root : eval P x = 0) :
    variableLeaf.read x = (eval CenterAProduct.centerA x)^2 := by
  simpa only [variableLeaf, Value.read] using PrimitiveASquare.eval_square root

set_option exponentiation.threshold 1280 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem checked : traceOK P seeds program rows := by
  decide +kernel

-- In the first row, reference 3 is its own not-yet-present result.
def badIndexProgram : List Op := [.lin 0 3 1 (-1), .lin 1 2 1 (-1), .mul 3 4]

set_option exponentiation.threshold 1280 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem bad_index_rejected : ¬ traceOK P seeds badIndexProgram rows := by
  decide +kernel

private theorem run_program {K : Type*} [CommRing K] (u v w : K) :
    run [u,v,w] program = some [u,v,w,u-w,v-w,(u-w)*(v-w)] := by
  let a : K := ((1 : Int) : K)*u + ((-1 : Int) : K)*w
  let b : K := ((1 : Int) : K)*v + ((-1 : Int) : K)*w
  change some [u,v,w,a,b,a*b] = _
  simp only [a, b, Int.cast_one, Int.cast_neg, one_mul, neg_mul, sub_eq_add_neg]

theorem eval_pair {K : Type*} [CommRing K] {x : K} (root : eval P x = 0) :
    pairOut.read x =
      ((eval (CenterAProduct.fixedCenter 1) x)^2 - (eval CenterAProduct.centerA x)^2) *
      ((eval (CenterAProduct.fixedCenter 4) x)^2 - (eval CenterAProduct.centerA x)^2) := by
  have ht := trace_read root program rows seeds checked
  change run [(fixedLeaf false).read x, (fixedLeaf true).read x, variableLeaf.read x] program =
    some [(fixedLeaf false).read x, (fixedLeaf true).read x, variableLeaf.read x,
      leftOut.read x, rightOut.read x, pairOut.read x] at ht
  rw [run_program] at ht
  have h := congrArg (fun s : Option (List K) => s.bind (fun l => l[5]?)) ht
  change some (((fixedLeaf false).read x-variableLeaf.read x) *
    ((fixedLeaf true).read x-variableLeaf.read x)) = some (pairOut.read x) at h
  rw [fixed_read false x, fixed_read true x, variable_read root] at h
  exact (Option.some.inj h).symm

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveAPairChain
