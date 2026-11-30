module

public import RKCert.ReviewedNative.ERKLateDuplicatePruning

/-! One-large-factor late ghost deletion. Extension and pointwise multiplication
are the genuine rooted-word operations of the original pruning module.
The guard tests original one-slot contexts on the physical A-column. -/

@[expose] public section
namespace RKResearch.ERKLateDuplicatePruning

universe u
variable {K : Type u} [Zero K] [One K] [Add K] [Sub K] [Mul K]
variable {n : Nat}

structure ContextScalarLaws (K : Type u) [Zero K] [One K] [Add K] [Sub K] [Mul K]
    extends ScalarLaws K where
  leftDistrib : ∀ x y z : K, x * (y + z) = x*y + x*z
  rightDistrib : ∀ x y z : K, (x + y) * z = x*z + y*z
  mulAssoc : ∀ x y z : K, (x*y)*z = x*(y*z)
  mulComm : ∀ x y : K, x*y = y*x

/-- Operations are listed from the hole out toward the elementary weight. -/
inductive ContextOp
  | advance : ContextOp
  | mulLeft : Word → ContextOp
  | mulRight : Word → ContextOp

def opCost : ContextOp → Nat
  | .advance => 1
  | .mulLeft t | .mulRight t => grade t

def contextCost : List ContextOp → Nat
  | [] => 0
  | op :: c => opCost op + contextCost c

def opEval (A : Vec K n → Vec K n) : ContextOp → Vec K n → Vec K n
  | .advance => A
  | .mulLeft t => fun x => prod (eval A t) x
  | .mulRight t => fun x => prod x (eval A t)

def contextEval (A : Vec K n → Vec K n) :
    List ContextOp → Vec K n → Vec K n
  | [] => id
  | op :: c => fun x => contextEval A c (opEval A op x)

theorem opLinear (laws : ContextScalarLaws K) (A : Vec K n → Vec K n)
    (ha : LinearStage A) (op : ContextOp) : LinearStage (opEval A op) := by
  cases op with
  | advance => exact ha
  | mulLeft t =>
    constructor
    · intro x y
      funext k
      exact laws.leftDistrib _ _ _
    · intro a x
      funext k
      show eval A t k * (a * x k) = a * (eval A t k * x k)
      rw [← laws.mulAssoc, laws.mulComm (eval A t k) a, laws.mulAssoc]
  | mulRight t =>
    constructor
    · intro x y
      funext k
      exact laws.rightDistrib _ _ _
    · intro a x
      funext k
      exact laws.mulAssoc _ _ _

theorem readContextLinear (laws : ContextScalarLaws K)
    (A : Vec K n → Vec K n) (b : Vec K n → K)
    (ha : LinearStage A) (hb : LinearOutput b) (c : List ContextOp) :
    LinearOutput (fun x => b (contextEval A c x)) := by
  induction c with
  | nil => exact hb
  | cons op c ih =>
    constructor
    · intro x y
      change b (contextEval A c (opEval A op (add x y))) =
        b (contextEval A c (opEval A op x)) + b (contextEval A c (opEval A op y))
      rw [(opLinear laws A ha op).1]
      exact ih.1 _ _
    · intro a x
      change b (contextEval A c (opEval A op (scale a x))) =
        a * b (contextEval A c (opEval A op x))
      rw [(opLinear laws A ha op).2]
      exact ih.2 _ _

/-- Kernels can be tested against the old operators only. With the indicated
budget, at most one factor of a product can see a changed high-grade child. -/
theorem patchContextRead (laws : ContextScalarLaws K)
    (i j : Fin n) (A : Vec K n → Vec K n) (b : Vec K n → K)
    (ha : LinearStage A) (hb : LinearOutput b)
    (m slack : Nat) (small : slack < m+2)
    (agree : ∀ t, grade t ≤ m → eval A t i = eval A t j)
    (killed : ∀ c, contextCost c ≤ slack → b (contextEval A c (A (basis j))) = 0)
    (t : Word) (c : List ContextOp) (budget : grade t + contextCost c ≤ m+2+slack) :
    b (contextEval A c (eval (patch i j A) t)) =
      b (contextEval A c (eval A t)) := by
  induction t generalizing c with
  | unit => rfl
  | advance t ih =>
    have next : grade t + contextCost (.advance :: c) ≤ m+2+slack := by
      simp [grade,contextCost,opCost] at budget ⊢
      omega
    have he : b (contextEval A c (A (eval (patch i j A) t))) =
        b (contextEval A c (A (eval A t))) := ih (.advance :: c) next
    change b (contextEval A c (A (redirect i j (eval (patch i j A) t)))) =
      b (contextEval A c (A (eval A t)))
    rw [← he]
    by_cases low : grade t ≤ m
    · have same : eval (patch i j A) t i = eval (patch i j A) t j := by
        rw [patchEval i j A m agree t (by omega)]
        exact agree t low
      rw [redirectFixed i j _ same]
    · have hcost : contextCost c ≤ slack := by
        simp [grade] at budget
        omega
      rw [redirectAdd laws.toScalarLaws,ha.1,ha.2]
      have hadd (x y : Vec K n) : b (contextEval A c (add x y)) =
          b (contextEval A c x) + b (contextEval A c y) :=
        (readContextLinear laws A b ha hb c).1 x y
      have hscale (a : K) (x : Vec K n) : b (contextEval A c (scale a x)) =
          a * b (contextEval A c x) := (readContextLinear laws A b ha hb c).2 a x
      rw [hadd,hscale,killed c hcost,laws.mulZero,laws.addZero]
  | mul t r it ir =>
    by_cases lowt : grade t ≤ m+1
    · by_cases lowr : grade r ≤ m+1
      · simp only [eval,patchEval i j A m agree t lowt,patchEval i j A m agree r lowr]
      · have next : grade r + contextCost (.mulLeft t :: c) ≤ m+2+slack := by
          simp [grade,contextCost,opCost] at budget ⊢
          omega
        simp only [eval,patchEval i j A m agree t lowt]
        exact ir (.mulLeft t :: c) next
    · have lowr : grade r ≤ m+1 := by simp [grade] at budget; omega
      have next : grade t + contextCost (.mulRight r :: c) ≤ m+2+slack := by
        simp [grade,contextCost,opCost] at budget ⊢
        omega
      simp only [eval,patchEval i j A m agree r lowr]
      exact it (.mulRight r :: c) next

/-- Exact one-stage reduction preserving all genuine words through grade
m+2+slack. The tested column is A e_j, not just e_j or an unweighted contrast. -/
theorem pruneOneLarge (laws : ContextScalarLaws K) (i j : Fin (n+1))
    (ordered : i.val < j.val) (A : Vec K (n+1) → Vec K (n+1))
    (b : Vec K (n+1) → K) (ha : LinearStage A) (hs : Strict A)
    (hb : LinearOutput b) (ghost : b (basis j)=0)
    (m slack : Nat) (small : slack < m+2)
    (agree : ∀ t, grade t ≤ m → eval A t i = eval A t j)
    (killed : ∀ c, contextCost c ≤ slack → b (contextEval A c (A (basis j)))=0) :
    ∃ (A' : Vec K n → Vec K n) (b' : Vec K n → K),
      LinearStage A' ∧ Strict A' ∧ LinearOutput b' ∧
      (∀ a, b' (basis a) = b (basis (skip j a))) ∧
      ∀ t, grade t ≤ m+2+slack → b' (eval A' t) = b (eval A t) := by
  have diff : i ≠ j := by intro e; subst i; omega
  let l := laws.toScalarLaws
  refine ⟨removeStage i j A,removeOutput j b,removeLinear l i j A ha,
    removeStrict i j ordered A hs,removeOutputLinear l j b hb,(fun a => retainedWeight j a b),?_⟩
  intro t ht
  rw [removeEval i j diff A t]
  simp only [removeOutput,padTrimAdd l j,hb.1,hb.2,ghost,laws.mulZero,laws.addZero]
  exact patchContextRead laws i j A b ha hb m slack small agree killed t [] (by simpa [contextCost])

/-- ERK12 specialization: agreement through grade seven; low outer contexts
of cost at most two on the actual A-column. The output weight of j is zero. -/
theorem pruneOrderTwelve (laws : ContextScalarLaws K) (i j : Fin (n+1))
    (ordered : i.val < j.val) (A : Vec K (n+1) → Vec K (n+1))
    (b : Vec K (n+1) → K) (ha : LinearStage A) (hs : Strict A)
    (hb : LinearOutput b) (ghost : b (basis j)=0)
    (agree : ∀ t, grade t ≤ 7 → eval A t i = eval A t j)
    (killed : ∀ c, contextCost c ≤ 2 → b (contextEval A c (A (basis j)))=0) :
    ∃ (A' : Vec K n → Vec K n) (b' : Vec K n → K),
      LinearStage A' ∧ Strict A' ∧ LinearOutput b' ∧
      (∀ a, b' (basis a) = b (basis (skip j a))) ∧
      ∀ t, grade t ≤ 11 → b' (eval A' t) = b (eval A t) :=
  pruneOneLarge laws i j ordered A b ha hs hb ghost 7 2 (by decide) agree killed

end RKResearch.ERKLateDuplicatePruning

#print axioms RKResearch.ERKLateDuplicatePruning.patchContextRead
#print axioms RKResearch.ERKLateDuplicatePruning.pruneOneLarge
#print axioms RKResearch.ERKLateDuplicatePruning.pruneOrderTwelve
