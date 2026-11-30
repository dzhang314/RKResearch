module

public import Init

/-!
Finite rooted source budgets for the real ERK12 signed splice. No
tableau constants, ordered field facts, arithmetic solver, or
assumptions about the number of ordinary rooted shapes enter.
-/

@[expose] public section
namespace ERK12Native.SourceBudget

open Lean.Grind

inductive Tree where
  | leaf
  | join (stem child : Tree)
  deriving DecidableEq

protected def Tree.size : Tree → Nat
  | .leaf => 1
  | .join a b => a.size + b.size

@[simp] theorem size_leaf : Tree.leaf.size = 1 := rfl
@[simp] theorem size_join (a b : Tree) :
    (Tree.join a b).size = a.size+b.size := rfl

theorem size_pos (t : Tree) : 0 < t.size := by
  induction t <;> simp_all [Tree.size] <;> omega

theorem leaf_of_size_one (t : Tree) (h : t.size = 1) : t = .leaf := by
  cases t with
  | leaf => rfl
  | join a b =>
    have ha := size_pos a
    have hb := size_pos b
    simp only [size_join] at h
    omega

def UnarySix : Tree → Prop
  | .join .leaf a => a.size = 6
  | _ => False

theorem unarySix_iff (t : Tree) :
    UnarySix t ↔ ∃ a, t = .join .leaf a ∧ a.size=6 := by
  cases t with
  | leaf => simp [UnarySix]
  | join a b =>
    cases a <;> simp [UnarySix]

theorem unarySix_size (t : Tree) (h : UnarySix t) : t.size=7 := by
  obtain ⟨a,rfl,ha⟩ := (unarySix_iff t).mp h
  simp [ha]

abbrev Word := List Bool
abbrev clock (n : Nat) (w : Word) : Word := List.replicate n false ++ w
abbrev primitive (w : Word) : Word := true :: w

@[simp] theorem clock_len (n : Nat) (w : Word) :
    (clock n w).length = n+w.length := by
  simp
@[simp] theorem clock_zero (w : Word) : clock 0 w=w := rfl

theorem clock_head (w : Word) (n : Nat) (hp : 0<n) :
    (clock n w).head? = some false := by
  cases n with
  | zero => omega
  | succ n => rfl

def Exceptional (t : Tree) (w : Word) : Prop :=
  UnarySix t ∧ w.length=5 ∧ w.head?=some true

/-- All data needed by the signed source induction. The suffix derivative
error and the single-source readout both act on the physical context.
The other two entries are the nominal scalar factors at a binary join. -/
structure Rules {K : Type u} [CommRing K]
    (err src : Tree → Word → K) (nom integ : Tree → K) : Prop where
  leaf_zero : ∀ w, err .leaf w=0
  nom_leaf : nom .leaf=1
  join_split : ∀ a b w, a.size+b.size+w.length≤12 →
    err (.join a b) w =
      integ b * err a (clock b.size w) +
      nom a * (src b (clock (a.size-1) w) + err b (primitive (clock (a.size-1) w)))
  source_small : ∀ t w, t.size≤5 → src t w=0
  source_short : ∀ t w, t.size+w.length≤11 → w.length≤3 → src t w=0
  source_six : ∀ t w, t.size=6 → w.length≤5 →
    (w.length≤4 ∨ w.head?≠some true) → src t w=0
  source_seven_nonunary : ∀ t w, t.size=7 → ¬UnarySix t → w.length≤4 → src t w=0
  source_pair : ∀ t w, t.size=6 → w.length=4 →
    src (.join .leaf t) w + src t (primitive w)=0

section
variable {K : Type u} [CommRing K]
variable {err src : Tree → Word → K} {nom integ : Tree → K}

theorem lower (H : Rules err src nom integ) (t : Tree) (ht : t.size≤6)
    (w : Word) (hw : t.size+w.length≤12) : err t w=0 := by
  induction t generalizing w with
  | leaf => exact H.leaf_zero _
  | join a b ha hb =>
    have pa := size_pos a
    have pb := size_pos b
    simp only [size_join] at ht hw
    rw [H.join_split a b w hw]
    rw [ha (by omega) _ (by simp; omega), H.source_small b _ (by omega),
      hb (by omega) _ (by simp; omega)]
    simp [Semiring.mul_zero,Semiring.add_zero]

theorem unary_six_read (H : Rules err src nom integ) (t : Tree)
    (ht : t.size=6) (w : Word) (hw : w.length≤5) :
    err (.join .leaf t) w=src t w := by
  rw [H.join_split .leaf t w (by simp; omega), H.leaf_zero, H.nom_leaf,
    lower H t (by omega) _ (by simp; omega)]
  simp [Semiring.mul_zero,Semiring.add_zero,Semiring.one_mul,AddCommMonoid.zero_add]

theorem total (H : Rules err src nom integ) (t : Tree) (w : Word)
    (hw : t.size+w.length≤12) (hn : ¬Exceptional t w) : err t w=0 := by
  induction t generalizing w with
  | leaf => exact H.leaf_zero _
  | join a b hA hB =>
    have pa := size_pos a
    have pb := size_pos b
    simp only [size_join] at hw
    let q := clock (a.size-1) w
    have qfit : b.size+q.length≤11 := by simp [q]; omega
    have leftFit : a.size+(clock b.size w).length≤12 := by simp; omega
    have leftNo : ¬Exceptional a (clock b.size w) := by
      intro hh
      have hf := hh.2.2
      rw [clock_head w b.size pb] at hf
      exact Bool.noConfusion (Option.some.inj hf)
    have leftZero := hA _ leftFit leftNo
    have rhsZero : src b q+err b (primitive q)=0 := by
      have qb : b.size+(primitive q).length≤12 := by simp; omega
      by_cases bsmall : b.size≤5
      · rw [H.source_small _ _ bsmall, lower H b (by omega) _ qb]
        exact Semiring.add_zero 0
      by_cases bSix : b.size=6
      · have nonbad : q.length≤4 ∨ q.head?≠some true := by
          by_cases hh : q.length≤4
          · exact Or.inl hh
          apply Or.inr
          intro hab
          by_cases aa : a.size=1
          · have hl := leaf_of_size_one a aa
            subst a
            have hq5 : q.length=5 := by omega
            have qeq : q=w := rfl
            rw [qeq] at hab hq5
            exact hn ⟨(unarySix_iff _).mpr ⟨b,rfl,bSix⟩,hq5,hab⟩
          · rw [show q.head?=some false from clock_head w _ (by omega)] at hab
            exact Bool.noConfusion (Option.some.inj hab)
        rw [H.source_six _ _ bSix (by omega) nonbad, lower H b (by omega) _ qb]
        exact Semiring.add_zero 0
      by_cases bSeven : b.size=7
      · by_cases bUnary : UnarySix b
        · obtain ⟨c,rfl,hc⟩ := (unarySix_iff _).mp bUnary
          rw [unary_six_read H c hc _ (by simp; omega)]
          by_cases hlen : q.length≤3
          · rw [H.source_short _ _ qfit hlen, H.source_six c _ hc (by simp; omega)
                (Or.inl (by simp; omega))]
            exact Semiring.add_zero 0
          · exact H.source_pair c q hc (by omega)
        · rw [H.source_seven_nonunary b q bSeven bUnary (by omega),
              hB _ qb (fun h => bUnary h.1)]
          exact Semiring.add_zero 0
      · rw [H.source_short _ _ qfit (by omega), hB _ qb ?_]
        · exact Semiring.add_zero 0
        · intro h
          exact bSeven (unarySix_size _ h.1)
    have split := H.join_split a b w hw
    change err (.join a b) w = _ + nom a * (src b q+err b (primitive q)) at split
    rw [split,leftZero,rhsZero]
    simp [Semiring.mul_zero,Semiring.add_zero]

theorem ordinary_output (H : Rules err src nom integ) (t : Tree) (ht : t.size≤12) :
    err t []=0 :=
  total H t [] (by simpa using ht) (by simp [Exceptional])

end

end ERK12Native.SourceBudget

#print axioms ERK12Native.SourceBudget.ordinary_output
