module
public import ERK12QZeroSquareArithmetic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

variable {A B : Type} {c : Ops A} {d : Ops B} {R : A → B → Prop}

/-- Relational semantics for the straight-line determinant program.
It does not identify a finite product with an unproved real value. -/
structure OpsAgreement (c : Ops A) (d : Ops B) (R : A → B → Prop) : Prop where
  int : ∀ n,R (c.int n) (d.int n)
  add : ∀ {a b x y},R a x → R b y → R (c.add a b) (d.add x y)
  neg : ∀ {a x},R a x → R (c.neg a) (d.neg x)
  mul : ∀ {a b x y},R a x → R b y → R (c.mul a b) (d.mul x y)

namespace OpsAgreement

theorem sub_agree (h : OpsAgreement c d R) {a b : A} {x y : B}
    (ax : R a x) (byy : R b y) : R (sub c a b) (sub d x y) :=
  h.add ax (h.neg byy)

theorem power_agree (h : OpsAgreement c d R) {a : A} {x : B} (ax : R a x)
    (n : Nat) : R (power c a n) (power d x n) := by
  induction n with
  | zero => exact h.int _
  | succ n ih => exact h.mul ax ih

theorem sum_agree (h : OpsAgreement c d R) {m : Nat → A} {p : Nat → B}
    (mp : ∀ j,R (m j) (p j)) (js : List Nat) :
    R (sum c (js.map m)) (sum d (js.map p)) := by
  induction js with
  | nil => exact h.int _
  | cons i js ih => exact h.add (mp _) ih

theorem det2_agree (h : OpsAgreement c d R) {M : Nat → Nat → A} {N : Nat → Nat → B}
    (mn : ∀ i j,R (M i j) (N i j)) :
    R (det2 c M) (det2 d N) :=
  h.sub_agree (h.mul (mn _ _) (mn _ _)) (h.mul (mn _ _) (mn _ _))

theorem det3_agree (h : OpsAgreement c d R) {M : Nat → Nat → A} {N : Nat → Nat → B}
    (mn : ∀ i j,R (M i j) (N i j)) :
    R (det3 c M) (det3 d N) :=
  h.add (h.sub_agree (h.mul (mn _ _) (h.det2_agree (fun _ _=>mn _ _)))
    (h.mul (mn _ _) (h.det2_agree (fun _ _=>mn _ _))))
    (h.mul (mn _ _) (h.det2_agree (fun _ _=>mn _ _)))

theorem det4_agree (h : OpsAgreement c d R) {M : Nat → Nat → A} {N : Nat → Nat → B}
    (mn : ∀ i j,R (M i j) (N i j)) :
    R (det4 c M) (det4 d N) :=
  h.sub_agree (h.add (h.sub_agree (h.mul (mn _ _) (h.det3_agree (fun _ _=>mn _ _)))
    (h.mul (mn _ _) (h.det3_agree (fun _ _=>mn _ _))))
    (h.mul (mn _ _) (h.det3_agree (fun _ _=>mn _ _))))
    (h.mul (mn _ _) (h.det3_agree (fun _ _=>mn _ _)))

theorem j420_agree (h : OpsAgreement c d R) {a : A} {x : B} (ax : R a x) (j : Nat) :
    R (j420 c a j) (j420 d x j) :=
  h.mul (h.int _) (h.power_agree ax _)

theorem jD_agree (h : OpsAgreement c d R) {a : A} {x : B} (ax : R a x) :
    R (jD c a) (jD d x) :=
  h.sum_agree (fun j=>h.mul (h.int _) (h.j420_agree ax j)) _

theorem jXD_agree (h : OpsAgreement c d R) {a : A} {x : B} (ax : R a x) :
    R (jXD c a) (jXD d x) :=
  h.sum_agree (fun j=>h.mul (h.int _) (h.j420_agree ax (j+1))) _

theorem firstRow_agree (h : OpsAgreement c d R) {a : A} {x : B} (ax : R a x) (j : Nat) :
    R (firstRow c a j) (firstRow d x j) := h.j420_agree ax _

theorem anchorRow_agree (h : OpsAgreement c d R) {a : A} {x : B} (ax : R a x) (j : Nat) :
    R (anchorRow c a j) (anchorRow d x j) := by
  unfold anchorRow
  apply h.add (h.j420_agree ax _)
  split
  · exact h.jD_agree ax
  · exact h.int _

theorem factorRead_agree (h : OpsAgreement c d R) {a b : A} {x y : B}
    (ax : R a x) (byy : R b y) (j : Nat) :
    R (factorRead c a b j) (factorRead d x y j) :=
  h.sub_agree (h.j420_agree byy _) (h.mul ax (h.firstRow_agree byy _))

theorem crossRow_agree (h : OpsAgreement c d R) {a b : A} {x y : B} (ax : R a x) (byy : R b y)
    (j : Nat) : R (crossRow c a b j) (crossRow d x y j) :=
  h.sub_agree (h.mul (h.factorRead_agree ax ax _) (h.jXD_agree byy))
    (h.mul (h.factorRead_agree ax byy _) (h.jXD_agree ax))

theorem constantRow_agree (h : OpsAgreement c d R) {a b : A} {x y : B} (ax : R a x) (byy : R b y)
    (early : Bool) (i j : Nat) :
    R (constantRow c early a b i j) (constantRow d early x y i j) := by
  unfold constantRow
  split
  · exact h.firstRow_agree ax _
  · split
    · exact h.anchorRow_agree ax _
    · exact h.crossRow_agree ax byy _

theorem pivot_agree (h : OpsAgreement c d R) (early : Bool) {M : Nat → Nat → A} {N : Nat → Nat → B}
    (mn : ∀ i j,R (M i j) (N i j)) :
    R (pivotDet c early M) (pivotDet d early N) := by
  cases early
  · exact h.det3_agree mn
  · exact h.det2_agree mn

theorem basis_agree (h : OpsAgreement c d R) (early : Bool)
    {M : Nat → Nat → A} {N : Nat → Nat → B} (mn : ∀ i j,R (M i j) (N i j))
    {a : A} {b : B} (ab : R a b) (i j : Nat) :
    R (scaledBasis c early M a i j) (scaledBasis d early N b i j) := by
  unfold scaledBasis
  dsimp only
  split
  · exact h.neg (h.pivot_agree early (fun _ _=>mn _ _))
  · split
    · exact ab
    · exact h.int _

theorem eval5_agree (h : OpsAgreement c d R) {P : Nat → A} {Q : Nat → B}
    (pq : ∀ j,R (P j) (Q j)) {a : A} {x : B} (ax : R a x) :
    R (eval5 c P a) (eval5 d Q x) :=
  h.sum_agree (fun j=>h.mul (pq j) (h.power_agree ax _)) _

theorem prim5_agree (h : OpsAgreement c d R) {P : Nat → A} {Q : Nat → B}
    (pq : ∀ j,R (P j) (Q j)) {a : A} {x : B} (ax : R a x) :
    R (primitiveX5 c P a) (primitiveX5 d Q x) :=
  h.sum_agree (fun j=>h.mul (pq j) (h.firstRow_agree ax _)) _

theorem sampleRead_agree (h : OpsAgreement c d R) (early : Bool)
    {M : Nat → Nat → A} {N : Nat → Nat → B} (mn : ∀ i j,R (M i j) (N i j))
    {a u v x : A} {b s t y : B} (ab : R a b) (us : R u s) (vt : R v t) (xy : R x y)
    (k : Nat) : R (sampleRead c early a M u v x k) (sampleRead d early b N s t y k) := by
  unfold sampleRead
  split
  · exact h.sub_agree (h.mul us (h.prim5_agree (mn _) xy))
      (h.mul vt (h.mul (h.int _) (h.mul xy (h.mul (h.sub_agree xy ab) (h.eval5_agree (mn _) xy)))))
  · let P : Nat → A := fun j=>c.add (c.mul u (M 0 j)) (c.mul v (M 1 j))
    let Q : Nat → B := fun j=>d.add (d.mul s (N 0 j)) (d.mul t (N 1 j))
    have pq (j : Nat) : R (P j) (Q j) := h.add (h.mul us (mn _ _)) (h.mul vt (mn _ _))
    dsimp only
    split
    · exact h.prim5_agree pq xy
    · have low := h.mul (h.sub_agree xy ab) (h.eval5_agree pq xy)
      split
      · exact low
      · exact h.mul xy low

theorem sampleSquare_agree (h : OpsAgreement c d R) (early : Bool)
    {Z : Nat → A} {Y : Nat → B} (zy : ∀ i,R (Z i) (Y i))
    {M : Nat → Nat → A} {N : Nat → Nat → B} (mn : ∀ i j,R (M i j) (N i j))
    (a i j : Nat) :
    R (sampleSquare c early Z a M i j) (sampleSquare d early Y a N i j) :=
  h.det3_agree (fun r k=>h.sampleRead_agree early mn (zy a) (h.int (sampleU j))
    (h.int (sampleV j)) (zy (skip a (skip i r))) k)

/-- Both finite rank outputs are related to the *same* exact
symbolic determinants for any interpretation of the inputs. -/
theorem rankData_agree (h : OpsAgreement c d R) (early : Bool)
    {Z : Nat → A} {Y : Nat → B} (zy : ∀ i,R (Z i) (Y i)) (a b : Nat) :
    R (rankData c early Z a b).1 (rankData d early Y a b).1 ∧
    R (rankData c early Z a b).2 (rankData d early Y a b).2 := by
  have matrel (i j : Nat) := h.constantRow_agree (zy a) (zy b) early i j
  have detrel := h.pivot_agree early matrel
  exact ⟨detrel,h.det4_agree (fun i j=>h.sampleSquare_agree early zy (h.basis_agree early matrel detrel) a i j)⟩

#print axioms rankData_agree

end OpsAgreement
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
