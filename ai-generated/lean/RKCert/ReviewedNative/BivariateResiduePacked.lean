module

public import RKCert.ReviewedNative.BivariateResidueSteps
public import RKCert.ReviewedNative.IntegerKroneckerTransfer

@[expose] public section
namespace RKResearch.Certified.IntegerPolyRootReplay.BivariateResidue

open IntegerPolyRootReplay.Kronecker

/-- Write the tensor as a circuit without multiplying coefficient lists. -/
def asCircuit : Tensor → Circuit
  | [] => .atom []
  | a::q => .add (.atom a) (.mul .y (asCircuit q))

theorem asCircuit_value {R : Type*} [CommRing R] (g u : R) (a : Tensor) :
    Kronecker.value g u (asCircuit a)=evaluate g u a := by
  induction a with
  | nil => rfl
  | cons a q ih => simp only [asCircuit,Kronecker.value,evaluate,ih]

/-- The three relations of the residue ring hold at these arguments. -/
structure RootCondition {R : Type*} [CommRing R] (m : Moduli) (g u : R) : Prop where
  char : (m.prime:R)=0
  diagonal : IntegerPolyRootReplay.eval m.diagonal g=0
  opening : evaluate g u m.opening=0

/-- A witness for equality modulo the two polynomial relations and the
integer prime. No quotient algebra, division or irreducibility is assumed. -/
structure IdealWitness where
  diagonalQuotient : Tensor
  openingQuotient : Tensor
  primeQuotient : Tensor

def idealCircuit (m : Moduli) (w : IdealWitness) : Circuit :=
  .add (.add (.mul (.atom m.diagonal) (asCircuit w.diagonalQuotient))
    (.mul (asCircuit m.opening) (asCircuit w.openingQuotient)))
    (.mul (.atom [m.prime]) (asCircuit w.primeQuotient))

def packedProduct (stride base : ℕ) (m : Moduli)
    (a b c : Tensor) (w : IdealWitness) : Bool :=
  Kronecker.check stride base
    (.sub (.mul (asCircuit a) (asCircuit b)) (asCircuit c))
    (idealCircuit m w)

theorem read_packed_product {R : Type*} [CommRing R] [Nontrivial R]
    {g u : R} {m : Moduli} (h : RootCondition m g u)
    {stride base : ℕ} {a b c : Tensor} {w : IdealWitness}
    (ok : packedProduct stride base m a b c w=true) :
    evaluate g u a*evaluate g u b=evaluate g u c := by
  unfold packedProduct at ok
  have z := Kronecker.of_check g u ok
  simp only [Kronecker.value,idealCircuit,asCircuit_value,IntegerPolyRootReplay.eval,
    mul_zero,add_zero,h.char,h.diagonal,h.opening,zero_mul] at z
  exact sub_eq_zero.mp z

theorem read_normal {R : Type*} [CommRing R] {g u : R} {m : Moduli}
    (h : RootCondition m g u) {a b : Tensor} (eq : m.normal a=b) :
    evaluate g u a=evaluate g u b := by
  have read := evaluate_normalized m.prime h.char h.diagonal h.opening m.innerDegree m.outerDegree a
  change evaluate g u (m.normal a)=evaluate g u a at read
  rw [eq] at read
  exact read.symm

theorem read_reduced {R : Type*} [CommRing R] {g u : R} {m : Moduli}
    (h : RootCondition m g u) {f : Circuit} {b : Tensor} (eq : m.reduced f=b) :
    Kronecker.value g u f=evaluate g u b := by
  have read := BivariateResidue.correct m.prime h.char h.diagonal h.opening m.innerDegree m.outerDegree f
  change evaluate g u (m.reduced f)=Kronecker.value g u f at read
  rw [eq] at read
  exact read.symm

theorem read_add_of {R : Type*} [CommRing R] {g u : R} {m : Moduli}
    (h : RootCondition m g u) {f k : Circuit} {a b c : Tensor}
    (ha : Kronecker.value g u f=evaluate g u a)
    (hb : Kronecker.value g u k=evaluate g u b) (s : m.normal (plus a b)=c) :
    Kronecker.value g u (.add f k)=evaluate g u c := by
  rw [Kronecker.value,ha,hb,←evaluate_plus]
  exact read_normal h s

theorem read_sub_of {R : Type*} [CommRing R] {g u : R} {m : Moduli}
    (h : RootCondition m g u) {f k : Circuit} {a b c : Tensor}
    (ha : Kronecker.value g u f=evaluate g u a)
    (hb : Kronecker.value g u k=evaluate g u b) (s : m.normal (minus a b)=c) :
    Kronecker.value g u (.sub f k)=evaluate g u c := by
  rw [Kronecker.value,ha,hb,←evaluate_minus]
  exact read_normal h s

theorem read_mul_of {R : Type*} [CommRing R] {g u : R} {m : Moduli}
    (h : RootCondition m g u) {f k : Circuit} {a b c : Tensor}
    (ha : Kronecker.value g u f=evaluate g u a)
    (hb : Kronecker.value g u k=evaluate g u b) (s : m.normal (times a b)=c) :
    Kronecker.value g u (.mul f k)=evaluate g u c := by
  rw [Kronecker.value,ha,hb,←evaluate_times]
  exact read_normal h s

theorem read_mul_of_packed {R : Type*} [CommRing R] [Nontrivial R]
    {g u : R} {m : Moduli} (h : RootCondition m g u)
    {f k : Circuit} {a b c : Tensor} {stride base : ℕ} {w : IdealWitness}
    (ha : Kronecker.value g u f=evaluate g u a)
    (hb : Kronecker.value g u k=evaluate g u b)
    (s : packedProduct stride base m a b c w=true) :
    Kronecker.value g u (.mul f k)=evaluate g u c := by
  rw [Kronecker.value,ha,hb]
  exact read_packed_product h s

end RKResearch.Certified.IntegerPolyRootReplay.BivariateResidue
