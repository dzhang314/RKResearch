module

public import RKCert.ReviewedNative.CausalCopyLocal
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! A retained decoder records a fixed linear read on a closed physical prefix.
Its coefficient rows and donor indices survive every causal fold in a block. -/

namespace RKResearch.Certified.SDIRKRetainedDecoder

open FiniteRootedTree TwoDonorDense CausalStageMerge
open scoped Matrix BigOperators

section Prefix

variable {R : Type*} [CommSemiring R] {s e d : ℕ}
    {A : Matrix (Fin s) (Fin s) R}
    {B : Matrix (Fin (s + e)) (Fin (s + e)) R}

/-- A closed initial block has its original entries and no taps to the suffix. -/
structure ClosedPrefix (A : Matrix (Fin s) (Fin s) R)
    (B : Matrix (Fin (s + e)) (Fin (s + e)) R) : Prop where
  same : ∀ i j : Fin s, B (i.castAdd e) (j.castAdd e) = A i j
  closed : ∀ (i : Fin s) (j : Fin e), B (i.castAdd e) (j.natAdd s) = 0

theorem ClosedPrefix.mulVec (h : ClosedPrefix A B) (v : Fin (s + e) → R) :
    (fun i : Fin s => (B *ᵥ v) (i.castAdd e)) =
      A *ᵥ fun i => v (i.castAdd e) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, h.same, h.closed]

theorem ClosedPrefix.normalized (h : ClosedPrefix A B) (t : FiniteRootedTree) :
    (fun i : Fin s => TwoDonorDense.normalized B t (i.castAdd e)) =
      TwoDonorDense.normalized A t := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    rw [normalized_join, normalized_join]
    change (fun i : Fin s => TwoDonorDense.normalized B t (i.castAdd e)) *
      ((u.order : R) • (fun i : Fin s => (B *ᵥ TwoDonorDense.normalized B u) (i.castAdd e))) = _
    rw [h.mulVec, ht, hu]

theorem ClosedPrefix.clocks (h : ClosedPrefix A B) (i : Fin s) :
    TwoDonorDense.clocks B (i.castAdd e) = TwoDonorDense.clocks A i :=
  congrFun (h.mulVec 1) i

theorem ClosedPrefix.pureAt (h : ClosedPrefix A B) {i : Fin s}
    (hi : PureAt A i d) : PureAt B (i.castAdd e) d := by
  intro t ht
  rw [h.clocks]
  exact (congrFun (h.normalized t) i).trans (hi t ht)

/-- Coefficient-form decoder on the actual normalized rooted columns. -/
def Decodes (A : Matrix (Fin s) (Fin s) R) (D : Matrix (Fin d) (Fin s) R) : Prop :=
  ∀ (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ d),
    D *ᵥ normalized A t = Pi.single ⟨(t.order : ℕ) - 1, by have := t.order.pos; omega⟩ 1

/-- The original decoder, with zeros on every subsequently born physical column. -/
def pad (e : ℕ) (D : Matrix (Fin d) (Fin s) R) :
    Matrix (Fin d) (Fin (s + e)) R :=
  fun i => Fin.addCases (D i) (fun _ => 0)

theorem ClosedPrefix.padDecoder (h : ClosedPrefix A B) {D : Matrix (Fin d) (Fin s) R}
    (decoded : Decodes A D) : Decodes B (pad e D) := by
  intro t ht
  have row (v : Fin (s+e) → R) :
      pad e D *ᵥ v = D *ᵥ (fun i => v (i.castAdd e)) := by
    funext i
    simp [pad, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  rw [row, h.normalized]
  exact decoded t ht

/-- The same closed-prefix assertion preserves the unnormalized rooted
columns, without cancelling any factorial (including a nonunit one). -/
theorem ClosedPrefix.phi (h : ClosedPrefix A B) (t : FiniteRootedTree) :
    (fun i : Fin s => Φ t B (i.castAdd e)) = Φ t A := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    change (fun i : Fin s => Φ t B (i.castAdd e)) *
      (fun i : Fin s => (B *ᵥ Φ u B) (i.castAdd e)) = Φ t A * (A *ᵥ Φ u A)
    rw [h.mulVec,ht,hu]

def padWeights (e : ℕ) (b : Fin s → R) : Fin (s+e) → R :=
  Fin.addCases b (fun _ => 0)

/-- Strictly old prefix rows and zero new output weights retain all ordinary
conditions and failures, even beyond the currently paid order. -/
theorem ClosedPrefix.hasOrder_pad (h : ClosedPrefix A B) (b : Fin s → R) (p : ℕ) :
    HasOrder p B (padWeights e b) ↔ HasOrder p A b := by
  have read (t : FiniteRootedTree) : padWeights e b ⬝ᵥ Φ t B = b ⬝ᵥ Φ t A := by
    have aligned : padWeights e b ⬝ᵥ Φ t B = b ⬝ᵥ (fun i : Fin s => Φ t B (i.castAdd e)) := by
      simp [padWeights,dotProduct,Fin.sum_univ_add]
    rwa [h.phi] at aligned
  simp only [HasOrder,read]

end Prefix


section Fold

variable {R : Type*} [CommSemiring R] {s copies fresh : ℕ}
    {A : Matrix (Fin s) (Fin s) R}
    {T : Matrix (Fin (s + copies + fresh)) (Fin (s + copies + fresh)) R}

/-- Removing only the virtual copied block can never change an old tap:
every removed column is above every retained old row. -/
theorem closedPrefix_fastFold (donor : Fin copies → Fin s)
    (lo : T.IsLowerTriangular)
    (same : ∀ i j : Fin s, T ((i.castAdd copies).castAdd fresh) ((j.castAdd copies).castAdd fresh) = A i j) :
    ClosedPrefix A (fastFoldMatrix donor T) := by
  have keep (i : Fin s) :
      keepHead s copies fresh (i.castAdd fresh) = (i.castAdd copies).castAdd fresh := by
    apply Fin.ext
    simp [keepHead, i.isLt]
  refine ⟨?_,?_⟩
  · intro i j
    change T (keepHead s copies fresh (i.castAdd fresh)) (keepHead s copies fresh (j.castAdd fresh)) +
      (∑ k : Fin copies, if donorLift fresh (donor k) = j.castAdd fresh then
        T (keepHead s copies fresh (i.castAdd fresh)) (copyIndex s fresh k) else 0) = A i j
    rw [keep,keep,same]
    have dead (k : Fin copies) :
        T ((i.castAdd copies).castAdd fresh) (copyIndex s fresh k) = 0 :=
      lo (show i.val < s+k.val from i.isLt.trans_le (Nat.le_add_right s k.val))
    simp [dead]
  · intro i j
    rw [fastFoldMatrix_eq]
    have folded := lower_folded lo (keepHead_mono s copies fresh) (keepHead_early donor)
    apply folded
    show i.val < s+j.val
    exact i.isLt.trans_le (Nat.le_add_right s j.val)

end Fold


section Schedule

/-- Physical decoder size used unchanged in every lift of this block. -/
def depth (m eps B : ℕ) : ℕ := m - 1 + eps + B

/-- Fresh labels are all `2*m + eps + 1` at entry, then just two. -/
def headBirths (m eps : ℕ) (j : ℕ) : ℕ :=
  if j=0 then 2*m+eps+1 else 2

def pins (m B j : ℕ) : ℕ := m-B+2*j

def liftWidth (m eps B j : ℕ) : ℕ := headBirths m eps j + pins m B j

def runWidth (m eps B : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => runWidth m eps B j + liftWidth m eps B j

def probeWidth (eps B : ℕ) : ℕ := B*(B+1+eps)

/-- Each successive depth `j+1` costs its evaluation deficit plus one. -/
theorem probeWidth_eq_sum (eps B : ℕ) :
    probeWidth eps B = ∑ j ∈ Finset.range B, (2*(j+1)+eps) := by
  induction B with
  | zero => simp [probeWidth]
  | succ B ih =>
    rw [Finset.sum_range_succ,← ih]
    unfold probeWidth
    ring

/-- The base decoder uses only its square bank of paid ordinary moments. -/
theorem baseHilbert_guard {m eps : ℕ} (mpos : 1≤m) (parity : eps≤1) :
    2*depth m eps 0-1 ≤ 2*m+eps-2 := by
  unfold depth
  omega

/-- At each new depth the ordinary moments pay precisely through the old
order. Their square minor is paid and the one-surplus size is the charged
physical probe count. Here `r` counts moment rows, not their largest index. -/
theorem probe_guards {m eps B j : ℕ} (Bcap : B≤m-1) (step : j<B) :
    let d := depth m eps (j+1)
    let r := m-(j+1)
    let P := 2*m+eps-2
    0<r ∧ r<d ∧ d-1+r=P ∧ 2*r-1≤P ∧ d-r+1=2*(j+1)+eps := by
  dsimp [depth]
  omega

def blockWidth (m eps B : ℕ) (cost : ℕ → ℕ → ℕ := probeWidth) : ℕ :=
  cost eps B + runWidth m eps B B

/-- The retained decoder is deep enough for the high-child split and no
larger than the currently paid old order. Pins count only physical rows. -/
theorem lift_guards {m eps B j : ℕ} (mpos : 1 ≤ m) (Bcap : B ≤ m-1) (step : j < B) :
    let t := 2*(m+j)+eps
    (t-1)/2 ≤ depth m eps B ∧ depth m eps B ≤ t-2 ∧
      t-depth m eps B-1 = pins m B j ∧ 0<pins m B j := by
  dsimp [depth,pins]
  omega

theorem sqrtBlock_le_prev {m : ℕ} (large : 5 ≤ m) : Nat.sqrt (4*m) ≤ m-1 := by
  rw [show m-1=(m-2)+1 by omega]
  have lt : 4*m < m*m := by
    have bound := Nat.mul_le_mul_left m large
    omega
  have h := Nat.sqrt_lt.mpr (show 4*m < m*m from lt)
  omega

theorem runWidth_succ (m eps B j : ℕ) :
    runWidth m eps B (j+1) =
      2*m+eps+1+2*j+(j+1)*(m-B)+j*(j+1) := by
  induction j with
  | zero => simp [runWidth,liftWidth,headBirths,pins]
  | succ j ih =>
    rw [runWidth,ih]
    simp only [liftWidth,headBirths,Nat.succ_ne_zero,ite_false,pins]
    ring

/-- The exact pin sum is `B*(m-1)`, since lift `j` needs `m-B+2*j` pins. It is smaller than the sum of the ordinary one-lift
pin budgets. -/
theorem blockWidth_exact {m eps B : ℕ} (positive : 0 < B) (cap : B ≤ m) :
    blockWidth m eps B = B*(B+1+eps)+(2*m+eps+1+2*(B-1))+B*(m-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [blockWidth,probeWidth,runWidth_succ]
  have split : m-1=(m-(j+1))+j := by omega
  rw [split]
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  ring

def baseline (m B : ℕ) : ℕ := ∑ j ∈ Finset.range B, (m+j-1)

private theorem twice_baseline {m : ℕ} (mpos : 1 ≤ m) (B : ℕ) :
    2*baseline m B = 2*B*(m-1)+B*(B-1) := by
  induction B with
  | zero => simp [baseline]
  | succ B ih =>
    rw [baseline,Finset.sum_range_succ,Nat.mul_add]
    change 2*baseline m B + 2*(m+B-1) = _
    rw [ih, show m+B-1=(m-1)+B by omega]
    cases B with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring

/-- A full block charges only its per-lift square-root budget. One shortened
terminal block has at most an additional `2*m` overhead. This is the exact
integer estimate underlying the written coefficient, not an asymptotic
claim about Lean's real-number library. -/
theorem blockWidth_le_charge {m eps B : ℕ} (mpos : 5 ≤ m) (parity : eps ≤ 1)
    (positive : 0 < B) (cap : B ≤ Nat.sqrt (4*m)) :
    blockWidth m eps B ≤
      (∑ j ∈ Finset.range B, (m+j-1+Nat.sqrt (4*(m+j))+6)) +
        (if B=Nat.sqrt (4*m) then 0 else 2*m) := by
  let k := Nat.sqrt (4*m)
  have kc : B≤k := cap
  have pay : B ≤ m := (cap.trans (sqrtBlock_le_prev mpos)).trans (Nat.sub_le _ _)
  have charge : baseline m B + B*(k+6) ≤
      ∑ j ∈ Finset.range B, (m+j-1+Nat.sqrt (4*(m+j))+6) := by
    have constant : (∑ _j ∈ Finset.range B, (k+6)) = B*(k+6) := by
      rw [Finset.sum_const_nat (fun _ _ => rfl),Finset.card_range]
    rw [baseline,←constant,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have mono : k≤Nat.sqrt (4*(m+j)) := Nat.sqrt_le_sqrt (by omega)
    omega
  have exactCount := blockWidth_exact (m:=m) (eps:=eps) positive pay
  have base := twice_baseline (m:=m) (by omega) B
  have bpred : B*(B-1)+B=B*B := by
    rw [← Nat.mul_succ,show (B-1).succ=B by omega]
  have badd : 2*(B-1)+2=2*B := by omega
  have small : eps*B≤B := by simpa using Nat.mul_le_mul_right B parity
  have cross : B*B≤B*k := Nat.mul_le_mul_left B kc
  have inc : 4*m < (k+1)*(k+1) :=
    Nat.sqrt_lt.mp (show Nat.sqrt (4*m)<k+1 from Nat.lt_succ_self k)
  have linear : 4*m ≤ k*k+2*k := by
    nlinarith only [inc]
  change _ ≤ _ + (if B=k then 0 else 2*m)
  by_cases full : B=k
  · rw [ite_eq_left full,add_zero]
    have work : blockWidth m eps B ≤ baseline m B + B*(k+6) := by
      have l : 4*m≤B*B+2*B := by rwa [full]
      nlinarith only [exactCount,base,bpred,badd,small,l,full,parity,positive]
    exact work.trans charge
  · rw [ite_eq_right full]
    have work : blockWidth m eps B ≤ baseline m B + B*(k+6) + 2*m := by
      nlinarith only [exactCount,base,bpred,badd,small,cross,parity,positive]
    exact work.trans (Nat.add_le_add_right charge _)

/-- Canonical greedy blocks. The `max` makes the definition total even
outside its meaningful range `m ≥ 5`. -/
def blockLength (m z : ℕ) : ℕ := min (max 1 (Nat.sqrt (4*m))) z

private theorem blockLength_pos {m z : ℕ} (hz : 0 < z) : 0 < blockLength m z :=
  lt_min (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hz

private theorem sqrt4_pos {m : ℕ} (h : 5 ≤ m) : 1 ≤ Nat.sqrt (4*m) :=
  Nat.le_sqrt.mpr (by omega)

theorem blockLength_eq {m z : ℕ} (h : 5 ≤ m) :
    blockLength m z = min (Nat.sqrt (4*m)) z := by
  rw [blockLength,max_eq_right (sqrt4_pos h)]

/-- The exact number of physical rows charged by the canonical block train,
excluding the constant-size all-fresh bootstrap. -/
def scheduleWidth (eps m z : ℕ) (cost : ℕ → ℕ → ℕ := probeWidth) : ℕ :=
  if _hz : z=0 then 0 else
    let B := blockLength m z
    blockWidth m eps B cost + scheduleWidth eps (m+B) (z-B) cost
termination_by z
decreasing_by exact Nat.sub_lt (Nat.pos_of_ne_zero _hz) (blockLength_pos (Nat.pos_of_ne_zero _hz))

/-- Across the whole train the shortened-block penalty is charged only
once, at the end. The charges use the exact integer square root. -/
theorem scheduleWidth_le_charge {eps : ℕ} (parity : eps≤1) (m z : ℕ) (large : 5≤m) :
    scheduleWidth eps m z ≤
      (∑ j ∈ Finset.range z, (m+j-1+Nat.sqrt (4*(m+j))+6)) + 2*(m+z-1) := by
  induction z using Nat.strong_induction_on generalizing m
  next z ih =>
    by_cases hz : z=0
    · subst z
      rw [scheduleWidth]
      simp
    let B := blockLength m z
    have hB : 0<B := blockLength_pos (Nat.pos_of_ne_zero hz)
    have leZ : B≤z := min_le_right _ _
    have eq : B=min (Nat.sqrt (4*m)) z := blockLength_eq large
    have cap : B≤Nat.sqrt (4*m) := by rw [eq]; exact min_le_left _ _
    have room : z-B<z := Nat.sub_lt (Nat.pos_of_ne_zero hz) hB
    have step := blockWidth_le_charge large parity hB cap
    rw [scheduleWidth, dite_eq_right hz]
    change blockWidth m eps B + scheduleWidth eps (m+B) (z-B) ≤ _
    by_cases full : B=Nat.sqrt (4*m)
    · rw [ite_eq_left full,add_zero] at step
      have tail := ih (z-B) room (m+B) (by omega)
      have zsum : B+(z-B)=z := Nat.add_sub_of_le leZ
      rw [← zsum,Finset.sum_range_add]
      have endEq : m+B+(z-B)-1=m+(B+(z-B))-1 := by omega
      have tailTerms :
          (∑ j ∈ Finset.range (z-B), (m+B+j-1+Nat.sqrt (4*(m+B+j))+6)) =
          ∑ j ∈ Finset.range (z-B), (m+(B+j)-1+Nat.sqrt (4*(m+(B+j)))+6) := by
        simp only [Nat.add_assoc]
      have both := Nat.add_le_add step tail
      rw [show B+(z-B)-B=z-B by omega]
      simpa only [tailTerms,endEq,← Nat.add_assoc] using both
    · have last : B=z := by omega
      rw [ite_eq_right full,last] at step
      rw [last,Nat.sub_self,scheduleWidth]
      exact step.trans (Nat.add_le_add_left (by omega) _)

end Schedule

section Actual

variable {R : Type*} [CommSemiring R]

/-- Exact ordinary common-diagonal tableau, already in physical order. -/
structure ExactTableauAt (R : Type*) [CommSemiring R] (γ : R) (p s : ℕ) where
  A : Matrix (Fin s) (Fin s) R
  b : Fin s → R
  lower : A.IsLowerTriangular
  diagonal : ∀ i, A i i = γ
  order : HasOrder p A b
  exactOrder : ¬HasOrder (p+1) A b

/-- Exact ordinary diagonal-one tableau, already in physical order. -/
structure ExactTableau (R : Type*) [CommSemiring R] (p s : ℕ) where
  A : Matrix (Fin s) (Fin s) R
  b : Fin s → R
  lower : A.IsLowerTriangular
  diagonal : ∀ i, A i i = 1
  order : HasOrder p A b
  exactOrder : ¬HasOrder (p+1) A b

/-- Preserve the old exact tableau interface as a diagonal-one view. -/
def ExactTableau.at {p s : ℕ} (T : ExactTableau R p s) : ExactTableauAt R 1 p s :=
  ⟨T.A,T.b,T.lower,T.diagonal,T.order,T.exactOrder⟩

def ExactTableau.ofAt {p s : ℕ} (T : ExactTableauAt R 1 p s) : ExactTableau R p s :=
  ⟨T.A,T.b,T.lower,T.diagonal,T.order,T.exactOrder⟩

/-- A fixed nested label family paid by literal old stage coordinates. -/
structure HeadsOn (label : ℕ → R) {s : ℕ} (A : Matrix (Fin s) (Fin s) R) (grade count : ℕ) where
  stage : Fin count ↪ Fin s
  clock : ∀ i, clocks A (stage i) = label i.val
  pureAt : ∀ i, PureAt A (stage i) grade

def HeadsOn.empty (label : ℕ → R) {s grade : ℕ} (A : Matrix (Fin s) (Fin s) R) : HeadsOn label A grade 0 :=
  ⟨⟨Fin.elim0,fun i => i.elim0⟩,fun i => i.elim0,fun i => i.elim0⟩

/-- Append only the fresh label suffix. The older representatives are kept
at their original physical positions, with the same exact clocks and grade. -/
def HeadsOn.append {label : ℕ → R} {s f a grade h : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {M : Matrix (Fin (s+(f+a))) (Fin (s+(f+a))) R}
    (old : HeadsOn label A grade h) (closed : ClosedPrefix A M)
    (bornClock : ∀ i : Fin f, clocks M ((i.castAdd a).natAdd s) = label (h+i.val))
    (bornPure : ∀ i : Fin f, PureAt M ((i.castAdd a).natAdd s) grade) :
    HeadsOn label M grade (h+f) := by
  let e : Fin h ⊕ Fin f ≃ Fin (h+f) := finSumFinEquiv
  let oldAt (i : Fin h) : Fin (s+(f+a)) := (old.stage i).castAdd (f+a)
  let newAt (i : Fin f) : Fin (s+(f+a)) := (i.castAdd a).natAdd s
  have oldInj : Function.Injective oldAt := (Fin.castAddEmb (f+a)).injective.comp old.stage.injective
  have newInj : Function.Injective newAt := (Fin.natAddEmb s).injective.comp (Fin.castAddEmb a).injective
  have sep (i : Fin h) (j : Fin f) : oldAt i ≠ newAt j := by
    intro eq
    have value : (old.stage i).val = s+j.val := congrArg Fin.val eq
    have := (old.stage i).isLt
    omega
  have inj : Function.Injective (Sum.elim oldAt newAt) := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (oldInj eq)
    · exact (sep i j eq).elim
    · exact (sep j i eq.symm).elim
    · exact congrArg Sum.inr (newInj eq)
  refine ⟨⟨Sum.elim oldAt newAt ∘ e.symm,inj.comp e.symm.injective⟩,?_,?_⟩
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    change clocks M (Sum.elim oldAt newAt (e.symm (e i))) = label (e i).val
    rw [Equiv.symm_apply_apply]
    cases i with
    | inl i => exact (closed.clocks (old.stage i)).trans (old.clock i)
    | inr i => exact bornClock i
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    change PureAt M (Sum.elim oldAt newAt (e.symm (e i))) grade
    rw [Equiv.symm_apply_apply]
    cases i with
    | inl i => exact closed.pureAt (old.pureAt i)
    | inr i => exact bornPure i

/-- Integer head labels paid by literal old stage coordinates. -/
structure Heads {s : ℕ} (A : Matrix (Fin s) (Fin s) R) (grade count : ℕ) where
  stage : Fin count ↪ Fin s
  clock : ∀ i, clocks A (stage i) = (i.val : R)
  pureAt : ∀ i, PureAt A (stage i) grade

def Heads.empty {s grade : ℕ} (A : Matrix (Fin s) (Fin s) R) : Heads A grade 0 :=
  ⟨⟨Fin.elim0,fun i => i.elim0⟩,fun i => i.elim0,fun i => i.elim0⟩

/-- The original natural-number labels are a special case of the shared
physical representative and append receipts. -/
def Heads.on {s grade count : ℕ} {A : Matrix (Fin s) (Fin s) R}
    (H : Heads A grade count) : HeadsOn (fun i => (i : R)) A grade count :=
  ⟨H.stage,H.clock,H.pureAt⟩

/-- Append only the fresh label suffix. The older representatives are kept
at their original physical positions, with the same exact clocks and grade. -/
def Heads.append {s f a grade h : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {M : Matrix (Fin (s+(f+a))) (Fin (s+(f+a))) R}
    (old : Heads A grade h) (closed : ClosedPrefix A M)
    (bornClock : ∀ i : Fin f, clocks M ((i.castAdd a).natAdd s) = ((h+i.val : ℕ) : R))
    (bornPure : ∀ i : Fin f, PureAt M ((i.castAdd a).natAdd s) grade) :
    Heads M grade (h+f) := by
  let got := old.on.append closed bornClock bornPure
  exact ⟨got.stage,got.clock,got.pureAt⟩

section DiagonalRaw

/-- One lift needs only its actual raw receipt. Its virtual block is the
current old head (possibly empty at block entry), followed by the truly
fresh labels and pins. `respects` is the exact all-rooted quotient, not a
purity-only equality of some small grade. -/
structure RawLiftAt {label : ℕ → R} {s h grade : ℕ} {A : Matrix (Fin s) (Fin s) R}
    (γ : R) (old : HeadsOn label A grade h) (p f a : ℕ) where
  T : Matrix (Fin (s+h+(f+a))) (Fin (s+h+(f+a))) R
  w : Fin (s+h+(f+a)) → R
  lower : T.IsLowerTriangular
  diagonal : ∀ i, T i i=γ
  same : ∀ i j : Fin s, T ((i.castAdd h).castAdd (f+a)) ((j.castAdd h).castAdd (f+a)) = A i j
  respects : Respects T (redirectHead old.stage) (keepHead s h (f+a))
  order : HasOrder p T w
  exactOrder : ¬HasOrder (p+1) T w
  bornClock : ∀ i : Fin f, clocks T (keepHead s h (f+a) ((i.castAdd a).natAdd s)) =
    label (h+i.val)
  bornPure : ∀ i : Fin f, PureAt T (keepHead s h (f+a) ((i.castAdd a).natAdd s)) grade

variable {label : ℕ → R} {γ : R} {s h grade p f a : ℕ} {A : Matrix (Fin s) (Fin s) R} {old : HeadsOn label A grade h}

def RawLiftAt.finish (L : RawLiftAt γ old p f a) : ExactTableauAt R γ p (s+(f+a)) where
  A := foldedMatrix (redirectHead old.stage) (keepHead s h (f+a)) L.T
  b := foldedWeights (redirectHead old.stage) L.w
  lower := lower_folded L.lower (keepHead_mono s h (f+a)) (keepHead_early old.stage)
  diagonal i := (diag_folded L.lower (redirect_keepHead old.stage) (keepHead_early old.stage) i).trans
    (L.diagonal _)
  order := (hasOrder_iff_folded L.respects L.w p).mp L.order
  exactOrder next := L.exactOrder ((hasOrder_iff_folded L.respects L.w (p+1)).mpr next)

theorem RawLiftAt.closed (L : RawLiftAt γ old p f a) : ClosedPrefix A L.finish.A := by
  simpa only [RawLiftAt.finish,fastFoldMatrix_eq] using
    closedPrefix_fastFold old.stage L.lower L.same

/-- Each fresh label is a real donor after the fold; all older head
donors are kept without a new row allocation. -/
def RawLiftAt.heads (L : RawLiftAt γ old p f a) : HeadsOn label L.finish.A grade (h+f) := by
  refine old.append L.closed ?_ ?_
  · intro i
    have clocksMap := congrFun (mulVec_pullback L.respects (1 : Fin (s+(f+a)) → R))
      (keepHead s h (f+a) ((i.castAdd a).natAdd s))
    have onePull : (1 : Fin (s+(f+a)) → R) ∘ redirectHead old.stage = 1 := rfl
    rw [onePull] at clocksMap
    have same : clocks L.T (keepHead s h (f+a) ((i.castAdd a).natAdd s)) =
        clocks L.finish.A ((i.castAdd a).natAdd s) := by
      simpa only [clocks,RawLiftAt.finish,Function.comp_apply,redirect_keepHead] using clocksMap
    exact same.symm.trans (L.bornClock i)
  · intro i
    have pure := (pure_folded_iff L.respects (keepHead s h (f+a) ((i.castAdd a).natAdd s)) grade).mp
      (L.bornPure i)
    simpa only [RawLiftAt.finish,redirect_keepHead] using pure


end DiagonalRaw

section LabeledRaw

/-- One lift needs only its actual raw receipt. Its virtual block is the
current old head (possibly empty at block entry), followed by the truly
fresh labels and pins. `respects` is the exact all-rooted quotient, not a
purity-only equality of some small grade. -/
structure RawLiftOn {label : ℕ → R} {s h grade : ℕ} {A : Matrix (Fin s) (Fin s) R}
    (old : HeadsOn label A grade h) (p f a : ℕ) where
  T : Matrix (Fin (s+h+(f+a))) (Fin (s+h+(f+a))) R
  w : Fin (s+h+(f+a)) → R
  lower : T.IsLowerTriangular
  diagonal : ∀ i, T i i=1
  same : ∀ i j : Fin s, T ((i.castAdd h).castAdd (f+a)) ((j.castAdd h).castAdd (f+a)) = A i j
  respects : Respects T (redirectHead old.stage) (keepHead s h (f+a))
  order : HasOrder p T w
  exactOrder : ¬HasOrder (p+1) T w
  bornClock : ∀ i : Fin f, clocks T (keepHead s h (f+a) ((i.castAdd a).natAdd s)) =
    label (h+i.val)
  bornPure : ∀ i : Fin f, PureAt T (keepHead s h (f+a) ((i.castAdd a).natAdd s)) grade

variable {label : ℕ → R} {s h grade p f a : ℕ} {A : Matrix (Fin s) (Fin s) R} {old : HeadsOn label A grade h}

/-- The centered/natural grid view at diagonal one uses the same raw fold. -/
def RawLiftOn.at (L : RawLiftOn old p f a) : RawLiftAt 1 old p f a :=
  ⟨L.T,L.w,L.lower,L.diagonal,L.same,L.respects,L.order,L.exactOrder,L.bornClock,L.bornPure⟩

def RawLiftOn.ofAt (L : RawLiftAt 1 old p f a) : RawLiftOn old p f a :=
  ⟨L.T,L.w,L.lower,L.diagonal,L.same,L.respects,L.order,L.exactOrder,L.bornClock,L.bornPure⟩

def RawLiftOn.finish (L : RawLiftOn old p f a) : ExactTableau R p (s+(f+a)) :=
  ExactTableau.ofAt L.at.finish

theorem RawLiftOn.closed (L : RawLiftOn old p f a) : ClosedPrefix A L.finish.A :=
  L.at.closed

/-- All existing head clocks and the genuinely fresh stages survive the fold. -/
def RawLiftOn.heads (L : RawLiftOn old p f a) : HeadsOn label L.finish.A grade (h+f) :=
  L.at.heads

end LabeledRaw

/-- One lift needs only its actual raw receipt. Its virtual block is the
current old head (possibly empty at block entry), followed by the truly
fresh labels and pins. `respects` is the exact all-rooted quotient, not a
purity-only equality of some small grade. -/
structure RawLift {s h grade : ℕ} {A : Matrix (Fin s) (Fin s) R}
    (old : Heads A grade h) (p f a : ℕ) where
  T : Matrix (Fin (s+h+(f+a))) (Fin (s+h+(f+a))) R
  w : Fin (s+h+(f+a)) → R
  lower : T.IsLowerTriangular
  diagonal : ∀ i, T i i=1
  same : ∀ i j : Fin s, T ((i.castAdd h).castAdd (f+a)) ((j.castAdd h).castAdd (f+a)) = A i j
  respects : Respects T (redirectHead old.stage) (keepHead s h (f+a))
  order : HasOrder p T w
  exactOrder : ¬HasOrder (p+1) T w
  bornClock : ∀ i : Fin f, clocks T (keepHead s h (f+a) ((i.castAdd a).natAdd s)) =
    ((h+i.val : ℕ) : R)
  bornPure : ∀ i : Fin f, PureAt T (keepHead s h (f+a) ((i.castAdd a).natAdd s)) grade

variable {s h grade p f a : ℕ} {A : Matrix (Fin s) (Fin s) R} {old : Heads A grade h}

/-- Retain the literal raw row receipt under the original label family. -/
def RawLift.on (L : RawLift old p f a) : RawLiftOn old.on p f a :=
  ⟨L.T,L.w,L.lower,L.diagonal,L.same,L.respects,L.order,L.exactOrder,L.bornClock,L.bornPure⟩

/-- Recover the existing public raw receipt from its specialized worker. -/
def RawLift.ofOn (L : RawLiftOn old.on p f a) : RawLift old p f a :=
  ⟨L.T,L.w,L.lower,L.diagonal,L.same,L.respects,L.order,L.exactOrder,L.bornClock,L.bornPure⟩

def RawLift.finish (L : RawLift old p f a) : ExactTableau R p (s+(f+a)) :=
  L.on.finish

theorem RawLift.closed (L : RawLift old p f a) : ClosedPrefix A L.finish.A :=
  L.on.closed

/-- Each fresh label is a real donor after the fold; all older head
donors are kept without a new row allocation. -/
def RawLift.heads (L : RawLift old p f a) : Heads L.finish.A grade (h+f) :=
  let H := L.on.heads
  ⟨H.stage,H.clock,H.pureAt⟩


def oldOrder (m eps j : ℕ) : ℕ := 2*(m+j)+eps-2

def oldHeadCount (m eps : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2*(m+j)+eps+1

theorem oldHeadCount_succ (m eps j : ℕ) :
    oldHeadCount m eps (j+1) = oldHeadCount m eps j + headBirths m eps j := by
  cases j with
  | zero => simp [oldHeadCount,headBirths]
  | succ j => simp [oldHeadCount,headBirths]; omega

/-- The single local weighted-lift input. The same decoder cap and head
purity are used throughout, and only actual fresh rows are retained. -/
def LiftProviderAt (R : Type*) [CommSemiring R] (γ : R) (label : ℕ → R) (m eps B : ℕ) : Prop :=
  ∀ j<B, ∀ {s : ℕ} (T : ExactTableauAt R γ (oldOrder m eps j) s),
    ∀ (heads : HeadsOn label T.A (depth m eps B+1) (oldHeadCount m eps j))
      (D : Matrix (Fin (depth m eps B)) (Fin s) R),
    Decodes T.A D →
      Nonempty (RawLiftAt γ heads (oldOrder m eps (j+1)) (headBirths m eps j) (pins m B j))

/-- Start with the already paid deep decoder on the physical old tableau.
Each application of the local receipt preserves its rows, updates the head
by true fresh births only, and uses exactly the scheduled new width. -/
theorem executeBlockAt {label : ℕ → R} {γ : R} {m eps B s : ℕ} (lift : LiftProviderAt R γ label m eps B)
    (T : ExactTableauAt R γ (oldOrder m eps 0) s)
    (D : Matrix (Fin (depth m eps B)) (Fin s) R) (decode : Decodes T.A D) :
    Nonempty (ExactTableauAt R γ (oldOrder m eps B) (s + runWidth m eps B B)) := by
  have go (j : ℕ) (cap : j≤B) :
      ∃ (T' : ExactTableauAt R γ (oldOrder m eps j) (s+runWidth m eps B j))
        (D' : Matrix (Fin (depth m eps B)) (Fin (s+runWidth m eps B j)) R),
        Decodes T'.A D' ∧ Nonempty (HeadsOn label T'.A (depth m eps B+1) (oldHeadCount m eps j)) := by
    induction j with
    | zero => exact ⟨T,D,decode,⟨HeadsOn.empty label T.A⟩⟩
    | succ j ih =>
      obtain ⟨T',D',dec,⟨head⟩⟩ := ih (by omega)
      obtain ⟨receipt⟩ := lift j (by omega) T' head D' dec
      have H := receipt.heads
      rw [←oldHeadCount_succ] at H
      rw [runWidth,← Nat.add_assoc]
      exact ⟨receipt.finish,pad _ D',receipt.closed.padDecoder dec,⟨H⟩⟩
  obtain ⟨T',_,_,_⟩ := go B le_rfl
  exact ⟨T'⟩

/-- The single local weighted-lift input. The same decoder cap and head
purity are used throughout, and only actual fresh rows are retained. -/
def LiftProviderOn (R : Type*) [CommSemiring R] (label : ℕ → R) (m eps B : ℕ) : Prop :=
  ∀ j<B, ∀ {s : ℕ} (T : ExactTableau R (oldOrder m eps j) s),
    ∀ (heads : HeadsOn label T.A (depth m eps B+1) (oldHeadCount m eps j))
      (D : Matrix (Fin (depth m eps B)) (Fin s) R),
    Decodes T.A D →
      Nonempty (RawLiftOn heads (oldOrder m eps (j+1)) (headBirths m eps j) (pins m B j))

private theorem LiftProviderOn.at {label : ℕ → R} {m eps B : ℕ} (L : LiftProviderOn R label m eps B) :
    LiftProviderAt R 1 label m eps B := by
  intro j hj s T H D dec
  obtain ⟨W⟩ := L j hj (ExactTableau.ofAt T) H D dec
  exact ⟨W.at⟩

/-- Start with the already paid deep decoder on the physical old tableau.
Each application of the local receipt preserves its rows, updates the head
by true fresh births only, and uses exactly the scheduled new width. -/
theorem executeBlockOn {label : ℕ → R} {m eps B s : ℕ} (lift : LiftProviderOn R label m eps B)
    (T : ExactTableau R (oldOrder m eps 0) s)
    (D : Matrix (Fin (depth m eps B)) (Fin s) R) (decode : Decodes T.A D) :
    Nonempty (ExactTableau R (oldOrder m eps B) (s + runWidth m eps B B)) := by
  obtain ⟨M⟩ := executeBlockAt lift.at T.at D decode
  exact ⟨ExactTableau.ofAt M⟩

/-- The single local weighted-lift input. The same decoder cap and head
purity are used throughout, and only actual fresh rows are retained. -/
def LiftProvider (R : Type*) [CommSemiring R] (m eps B : ℕ) : Prop :=
  ∀ j<B, ∀ {s : ℕ} (T : ExactTableau R (oldOrder m eps j) s),
    ∀ (heads : Heads T.A (depth m eps B+1) (oldHeadCount m eps j))
      (D : Matrix (Fin (depth m eps B)) (Fin s) R),
    Decodes T.A D →
      Nonempty (RawLift heads (oldOrder m eps (j+1)) (headBirths m eps j) (pins m B j))

private theorem LiftProvider.on {m eps B : ℕ} (L : LiftProvider R m eps B) :
    LiftProviderOn R (fun i => (i : R)) m eps B := by
  intro j hj s T H D dec
  let old : Heads T.A (depth m eps B+1) (oldHeadCount m eps j) :=
    ⟨H.stage,H.clock,H.pureAt⟩
  obtain ⟨out⟩ := L j hj T old D dec
  exact ⟨out.on⟩

/-- Start with the already paid deep decoder on the physical old tableau.
Each application of the local receipt preserves its rows, updates the head
by true fresh births only, and uses exactly the scheduled new width. -/
theorem executeBlock {m eps B s : ℕ} (lift : LiftProvider R m eps B)
    (T : ExactTableau R (oldOrder m eps 0) s)
    (D : Matrix (Fin (depth m eps B)) (Fin s) R) (decode : Decodes T.A D) :
    Nonempty (ExactTableau R (oldOrder m eps B) (s + runWidth m eps B B)) :=
  executeBlockOn lift.on T D decode

/-- The only input from the bank construction: build the one initial deep
decoder in exactly the scheduled zero-old-output probe positions. This may
use a CRT chooser, or any other verified constructor of the same count. -/
def BlockPreparationAt (R : Type*) [CommSemiring R] (γ : R) (m eps B : ℕ)
    (cost : ℕ → ℕ → ℕ := probeWidth) : Prop :=
  ∀ {s : ℕ} (T : ExactTableauAt R γ (oldOrder m eps 0) s),
    ∃ (A' : Matrix (Fin (s+cost eps B)) (Fin (s+cost eps B)) R),
      ClosedPrefix T.A A' ∧ A'.IsLowerTriangular ∧ (∀ i, A' i i = γ) ∧
      ∃ D : Matrix (Fin (depth m eps B)) (Fin (s+cost eps B)) R, Decodes A' D

/-- The only input from the bank construction: build the one initial deep
decoder in exactly the scheduled zero-old-output probe positions. This may
use a CRT chooser, or any other verified constructor of the same count. -/
def BlockPreparation (R : Type*) [CommSemiring R] (m eps B : ℕ)
    (cost : ℕ → ℕ → ℕ := probeWidth) : Prop :=
  ∀ {s : ℕ} (T : ExactTableau R (oldOrder m eps 0) s),
    ∃ (A' : Matrix (Fin (s+cost eps B)) (Fin (s+cost eps B)) R),
      ClosedPrefix T.A A' ∧ A'.IsLowerTriangular ∧ (∀ i, A' i i = 1) ∧
      ∃ D : Matrix (Fin (depth m eps B)) (Fin (s+cost eps B)) R, Decodes A' D

theorem BlockPreparation.at {m eps B : ℕ} {cost : ℕ → ℕ → ℕ}
    (prep : BlockPreparation R m eps B cost) : BlockPreparationAt R 1 m eps B cost :=
  fun T => prep (ExactTableau.ofAt T)

theorem BlockPreparation.ofAt {m eps B : ℕ} {cost : ℕ → ℕ → ℕ}
    (prep : BlockPreparationAt R 1 m eps B cost) : BlockPreparation R m eps B cost :=
  fun T => prep T.at

theorem executePreparedBlockAt {label : ℕ → R} {γ : R} {m eps B s : ℕ} {cost : ℕ → ℕ → ℕ}
    (prepare : BlockPreparationAt R γ m eps B cost)
    (lift : LiftProviderAt R γ label m eps B) (T : ExactTableauAt R γ (oldOrder m eps 0) s) :
    Nonempty (ExactTableauAt R γ (oldOrder (m+B) eps 0) (s+blockWidth m eps B cost)) := by
  obtain ⟨A',closed,lo,di,D,decode⟩ := prepare T
  let ready : ExactTableauAt R γ (oldOrder m eps 0) (s+cost eps B) :=
    ⟨A',padWeights _ T.b,lo,di,(closed.hasOrder_pad T.b _).mpr T.order,
      fun next => T.exactOrder ((closed.hasOrder_pad T.b _).mp next)⟩
  have out := executeBlockAt lift ready D decode
  simpa only [blockWidth,← Nat.add_assoc,oldOrder,Nat.add_zero] using out

theorem executePreparedBlockOn {label : ℕ → R} {m eps B s : ℕ} {cost : ℕ → ℕ → ℕ}
    (prepare : BlockPreparation R m eps B cost)
    (lift : LiftProviderOn R label m eps B) (T : ExactTableau R (oldOrder m eps 0) s) :
    Nonempty (ExactTableau R (oldOrder (m+B) eps 0) (s+blockWidth m eps B cost)) := by
  obtain ⟨M⟩ := executePreparedBlockAt prepare.at lift.at T.at
  exact ⟨ExactTableau.ofAt M⟩

theorem executePreparedBlock {m eps B s : ℕ} {cost : ℕ → ℕ → ℕ}
    (prepare : BlockPreparation R m eps B cost)
    (lift : LiftProvider R m eps B) (T : ExactTableau R (oldOrder m eps 0) s) :
    Nonempty (ExactTableau R (oldOrder (m+B) eps 0) (s+blockWidth m eps B cost)) :=
  executePreparedBlockOn prepare lift.on T

/-- A single block-schedule client. The bank and one-lift providers are
used only on the literal range funded by this target. No CRT, unit pivot,
field operation, or choice of moments is assumed by the scheduling lemma. -/
theorem executeScheduleAt {label : ℕ → R} {γ : R} {eps limit : ℕ} {cost : ℕ → ℕ → ℕ}
    (providers : ∀ m B, 5≤m → 0<B → B≤Nat.sqrt (4*m) → m+B≤limit →
      BlockPreparationAt R γ m eps B cost ∧ LiftProviderAt R γ label m eps B)
    (m z : ℕ) (large : 5≤m) (within : m+z≤limit)
    {s : ℕ} (T : ExactTableauAt R γ (oldOrder m eps 0) s) :
    Nonempty (ExactTableauAt R γ (oldOrder (m+z) eps 0) (s+scheduleWidth eps m z cost)) := by
  induction z using Nat.strong_induction_on generalizing m s
  next z ih =>
    by_cases hz : z=0
    · subst z
      rw [scheduleWidth]
      exact ⟨T⟩
    let B := blockLength m z
    have step : 0<B := blockLength_pos (Nat.pos_of_ne_zero hz)
    have leZ : B≤z := min_le_right _ _
    have sqrtCap : B≤Nat.sqrt (4*m) := by
      change blockLength m z≤_
      rw [blockLength_eq large]
      exact min_le_left _ _
    obtain ⟨prepare,lift⟩ := providers m B large step sqrtCap (by omega)
    obtain ⟨T'⟩ := executePreparedBlockAt prepare lift T
    have next := ih (z-B) (Nat.sub_lt (Nat.pos_of_ne_zero hz) step) (m+B) (by omega)
      (by omega) T'
    rw [scheduleWidth,dite_eq_right hz]
    have last : m+B+(z-B)=m+z := by omega
    rw [last,Nat.add_assoc] at next
    exact next

/-- A single block-schedule client. The bank and one-lift providers are
used only on the literal range funded by this target. No CRT, unit pivot,
field operation, or choice of moments is assumed by the scheduling lemma. -/
theorem executeScheduleOn {label : ℕ → R} {eps limit : ℕ} {cost : ℕ → ℕ → ℕ}
    (providers : ∀ m B, 5≤m → 0<B → B≤Nat.sqrt (4*m) → m+B≤limit →
      BlockPreparation R m eps B cost ∧ LiftProviderOn R label m eps B)
    (m z : ℕ) (large : 5≤m) (within : m+z≤limit)
    {s : ℕ} (T : ExactTableau R (oldOrder m eps 0) s) :
    Nonempty (ExactTableau R (oldOrder (m+z) eps 0) (s+scheduleWidth eps m z cost)) := by
  obtain ⟨M⟩ := executeScheduleAt (fun m B lo pos cap bound =>
    let ⟨prep,lift⟩ := providers m B lo pos cap bound
    ⟨prep.at,lift.at⟩) m z large within T.at
  exact ⟨ExactTableau.ofAt M⟩

/-- A single block-schedule client. The bank and one-lift providers are
used only on the literal range funded by this target. No CRT, unit pivot,
field operation, or choice of moments is assumed by the scheduling lemma. -/
theorem executeSchedule {eps limit : ℕ} {cost : ℕ → ℕ → ℕ}
    (providers : ∀ m B, 5≤m → 0<B → B≤Nat.sqrt (4*m) → m+B≤limit →
      BlockPreparation R m eps B cost ∧ LiftProvider R m eps B)
    (m z : ℕ) (large : 5≤m) (within : m+z≤limit)
    {s : ℕ} (T : ExactTableau R (oldOrder m eps 0) s) :
    Nonempty (ExactTableau R (oldOrder (m+z) eps 0) (s+scheduleWidth eps m z cost)) :=
  executeScheduleOn (fun m B lo pos cap within =>
    let ⟨prep,lift⟩ := providers m B lo pos cap within
    ⟨prep,lift.on⟩) m z large within T

/-- The finite stage bound exported to the upper construction, after
any protected bootstrap to order eight or nine. The clock chooser and
actual raw pin lift are explicitly separate provider hypotheses. -/
theorem executeFromEightOrNineAt {label : ℕ → R} {γ : R} {eps N s : ℕ} (parity : eps≤1) (large : 4≤N)
    (providers : ∀ m B, 5≤m → 0<B → B≤Nat.sqrt (4*m) → m+B≤N+1 →
      BlockPreparationAt R γ m eps B ∧ LiftProviderAt R γ label m eps B)
    (T : ExactTableauAt R γ (8+eps) s) :
    ∃ (w : ℕ), Nonempty (ExactTableauAt R γ (2*N+eps) w) ∧
      w ≤ s + (∑ j ∈ Finset.range (N-4), (4+j+Nat.sqrt (4*(5+j))+6)) + 2*N := by
  let z := N-4
  have start : ExactTableauAt R γ (oldOrder 5 eps 0) s := by
    rw [show oldOrder 5 eps 0=8+eps by unfold oldOrder; omega]
    exact T
  have out := executeScheduleAt providers 5 z (by decide) (by dsimp [z]; omega) start
  have last : oldOrder (5+z) eps 0=2*N+eps := by dsimp [oldOrder,z]; omega
  rw [last] at out
  refine ⟨s+scheduleWidth eps 5 z,out,?_⟩
  have budget := scheduleWidth_le_charge parity 5 z (by decide)
  have terms : (∑ j ∈ Finset.range z, (5+j-1+Nat.sqrt (4*(5+j))+6)) =
      ∑ j ∈ Finset.range z, (4+j+Nat.sqrt (4*(5+j))+6) := by
    apply Finset.sum_congr rfl
    intro j _
    omega
  rw [terms, show 5+z-1=N by dsimp [z]; omega] at budget
  simpa only [z,Nat.add_assoc] using Nat.add_le_add_left budget s

/-- The finite stage bound exported to the upper construction, after
any protected bootstrap to order eight or nine. The clock chooser and
actual raw pin lift are explicitly separate provider hypotheses. -/
theorem executeFromEightOrNineOn {label : ℕ → R} {eps N s : ℕ} (parity : eps≤1) (large : 4≤N)
    (providers : ∀ m B, 5≤m → 0<B → B≤Nat.sqrt (4*m) → m+B≤N+1 →
      BlockPreparation R m eps B ∧ LiftProviderOn R label m eps B)
    (T : ExactTableau R (8+eps) s) :
    ∃ (w : ℕ), Nonempty (ExactTableau R (2*N+eps) w) ∧
      w ≤ s + (∑ j ∈ Finset.range (N-4), (4+j+Nat.sqrt (4*(5+j))+6)) + 2*N := by
  obtain ⟨w,⟨M⟩,bound⟩ := executeFromEightOrNineAt parity large (fun m B lo pos cap bound =>
    let ⟨prep,lift⟩ := providers m B lo pos cap bound
    ⟨prep.at,lift.at⟩) T.at
  exact ⟨w,⟨ExactTableau.ofAt M⟩,bound⟩

/-- The finite stage bound exported to the upper construction, after
any protected bootstrap to order eight or nine. The clock chooser and
actual raw pin lift are explicitly separate provider hypotheses. -/
theorem executeFromEightOrNine {eps N s : ℕ} (parity : eps≤1) (large : 4≤N)
    (providers : ∀ m B, 5≤m → 0<B → B≤Nat.sqrt (4*m) → m+B≤N+1 →
      BlockPreparation R m eps B ∧ LiftProvider R m eps B)
    (T : ExactTableau R (8+eps) s) :
    ∃ (w : ℕ), Nonempty (ExactTableau R (2*N+eps) w) ∧
      w ≤ s + (∑ j ∈ Finset.range (N-4), (4+j+Nat.sqrt (4*(5+j))+6)) + 2*N :=
  executeFromEightOrNineOn parity large (fun m B lo pos cap within =>
    let ⟨prep,lift⟩ := providers m B lo pos cap within
    ⟨prep,lift.on⟩) T

end Actual

end RKResearch.Certified.SDIRKRetainedDecoder
