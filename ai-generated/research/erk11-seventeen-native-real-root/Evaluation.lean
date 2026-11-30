module

public import JetSound
public import ShortTheorem

@[expose] public section
namespace ERKShort
open Finset
noncomputable def origin (j : Fin 8) : ℝ := (shortCenter[j.val]!:ℝ)/U
def adm (x : V8) : Prop := ∀ j : Fin 8, (variableJ j.val true).x.bound (x j)
def varIx (l : Nat) : Fin 8 := ⟨l%8,Nat.mod_lt _ (by decide)⟩

noncomputable def expr (f l r : Nat) (x : V8) (v : Nat→ℝ) : ℝ :=
  match f with
  | 0 => (shortQ[l]!.1:ℝ)/(shortQ[l]!.2:ℝ)
  | 1 => x (varIx l)
  | 2 => v l+v r
  | 3 => -v l
  | 4 => v l*v r
  | 5 => (v l)⁻¹
  | _ => 0
noncomputable def value (x : V8) (i : Nat) : ℝ :=
  let o:=opcode i
  expr (o/(16384*16384)) (o/16384%16384) (o%16384) x
    (fun j => if h:j < i then value x j else 0)
termination_by i

private def opCheck (f l r i : Nat) : Option Item := do
  match f with
  | 0 => do
    guard (l < shortQ.size)
    let (n,d):=shortQ[l]!
    guard (0<d)
    let x:=Box.literal n d
    pure ⟨x,undiff x⟩
  | 1 => do
    guard (l<8); pure ⟨Box.point shortCenter[l]!,variableJ l true⟩
  | 2 => do
    guard (l < i && r < i)
    let a:=logged l;let b:=logged r
    pure ⟨a.pt.add b.pt,a.jb.add b.jb⟩
  | 3 => do
    guard (l < i)
    let a:=logged l;pure ⟨a.pt.neg,a.jb.neg⟩
  | 4 => do
    guard (l < i && r < i)
    let a:=logged l;let b:=logged r
    pure ⟨a.pt.mul b.pt,a.jb.mul b.jb⟩
  | 5 => do
    guard (l < i)
    let a:=logged l;let v←a.pt.inv?;let w←a.jb.inv?;pure ⟨v,w⟩
  | _ => none
private theorem lcheck (i : Nat) : line i =
    opCheck (opcode i/(16384*16384)) (opcode i/16384%16384) (opcode i%16384) i := rfl

def traceSound (q : Item) (dx : V8) (pc sx sy : ℝ) : Prop :=
  q.pt.bound pc ∧ q.jb.sec dx sx sy

set_option maxHeartbeats 3000000 in
private theorem single (f l r i : Nat) (x y : V8) (hx : adm x) (hy : adm y)
    (vc vx vy : Nat→ℝ) (ih : ∀ j < i, traceSound (logged j) (x-y) (vc j) (vx j) (vy j))
    (hc : opCheck f l r i=some (logged i)) : traceSound (logged i) (x-y)
      (expr f l r origin vc) (expr f l r x vx) (expr f l r y vy) := by
  cases f with
  | zero =>
    by_cases hl : l < shortQ.size
    · generalize hdq : shortQ[l]! = q at *
      obtain ⟨n,d⟩:=q
      have hp : shortQ[l] = (n,d) := by simpa [hl] using hdq
      by_cases hd : 0<d
      · simp [opCheck,hl,hp,hd,guard] at hc
        rw [←hc]; simp only [expr,hdq]
        exact ⟨Box.bound_rat n d hd,Jet.sec_const _ (Box.bound_rat n d hd)⟩
      · simp [opCheck,hl,hp,hd,guard] at hc
    · simp [opCheck,hl,guard] at hc
  | succ f =>
    cases f with
    | zero =>
      by_cases hl : l<8
      · simp [opCheck,hl,guard] at hc
        have vv : (varIx l).val=l := Nat.mod_eq_of_lt hl
        rw [←hc]; refine ⟨?_,?_⟩
        · simp only [expr,origin,vv]; exact Box.bound_point _
        · have ve : varIx l=(⟨l,hl⟩:Fin 8) := Fin.ext vv
          simp only [expr,ve]
          exact Jet.sec_var ⟨l,hl⟩ x y (x-y) (fun _ => rfl) (hx _) (hy _)
      · simp [opCheck,hl,guard] at hc
    | succ f =>
      cases f with
      | zero =>
        by_cases hl : l < i <;> by_cases hr : r < i <;> simp [opCheck,hl,hr,guard] at hc
        rw [←hc]; exact ⟨Box.bound_add (ih l hl).1 (ih r hr).1,
          Jet.sec_add (ih l hl).2 (ih r hr).2⟩
      | succ f =>
        cases f with
        | zero =>
          by_cases hl : l < i <;> simp [opCheck,hl,guard] at hc
          rw [←hc]; exact ⟨Box.bound_neg (ih l hl).1,Jet.sec_neg (ih l hl).2⟩
        | succ f =>
          cases f with
          | zero =>
            by_cases hl : l < i <;> by_cases hr : r < i <;> simp [opCheck,hl,hr,guard] at hc
            rw [←hc]; exact ⟨Box.bound_mul (ih l hl).1 (ih r hr).1,
              Jet.sec_mul (ih l hl).2 (ih r hr).2⟩
          | succ f =>
            cases f with
            | zero =>
              by_cases hl : l < i
              · cases hv : (logged l).pt.inv? with
                | none => simp [opCheck,hl,guard,hv] at hc
                | some a =>
                  cases hj : (logged l).jb.inv? with
                  | none => simp [opCheck,hl,guard,hv,hj] at hc
                  | some q =>
                    simp [opCheck,hl,guard,hv,hj] at hc
                    rw [←hc];exact ⟨(Box.bound_inv (ih l hl).1 hv).2,Jet.sec_inv (ih l hl).2 hj⟩
              · simp [opCheck,hl,guard] at hc
            | succ f => simp [opCheck] at hc

/-- The entire frozen native register trace bounds true evaluations and gives an
actual two-point expansion at every admissible pair. The hardware evaluator is not used. -/
theorem true_registers (x y : V8) (hx : adm x) (hy : adm y) : ∀ i, i<1304 →
    traceSound (logged i) (x-y) (value origin i) (value x i) (value y i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have cr := all_registers i hi
    rw [lcheck] at cr
    rw [value.eq_1 origin i,value.eq_1 x i,value.eq_1 y i]
    apply single _ _ _ i x y hx hy _ _ _ _ cr
    intro j hj; simpa only [dif_pos hj] using ih j hj (by omega)

noncomputable def residual (x : V8) : V8 := fun j => value x shortOut[j.val]!
#print axioms true_registers
end ERKShort
