module

public import Sharper
public import PhAll

@[expose] public section
namespace ERKPhysical
open ERKShort
noncomputable def exprAt (i f l r : Nat) (x : V8) (v : Nat→ℝ) : ℝ :=
  match f with
  | 0 => ((qc i l).1:ℝ)/((qc i l).2:ℝ)
  | 1 => x (varIx l)
  | 2 => v l+v r
  | 3 => -v l
  | 4 => v l*v r
  | 5 => (v l)⁻¹
  | _ => 0
noncomputable def valAt (x : V8) (i : Nat) : ℝ :=
  let o:=ERKPhysical.opcode i
  exprAt i (o/(16384*16384)) (o/16384%16384) (o%16384) x
    (fun j=>if h:j < i then valAt x j else 0)
termination_by i

private theorem oldExpr {i : Nat} (hi : i<1304) (f l r : Nat) (x : V8) (v : Nat→ℝ) :
    exprAt i f l r x v=ERKShort.expr f l r x v := by
  match f with
  | 0 => simp [exprAt,ERKShort.expr,qc,hi]
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | _+6 => rfl

theorem old_program_agrees (x : V8) : ∀ i,i<1304→valAt x i=ERKShort.value x i := by
  intro i;induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rw [valAt.eq_1 x i,ERKShort.value.eq_1 x i]
    have opOld : ERKPhysical.opcode i=ERKShort.opcode i := by unfold ERKPhysical.opcode; rw [if_pos hi]
    rw [opOld,oldExpr hi]
    congr 1
    funext j;by_cases h : j < i
    · simp only [dif_pos h];exact ih j h (by omega)
    · simp only [dif_neg h]

theorem root_vars (j : Fin 8) : (varBox j.val).bound (rootPoint j) := by
  have q:=(dist_le_pi_dist rootPoint origin j).trans (Metric.mem_closedBall.mp rootPoint_spec.1)
  rw [Real.dist_eq] at q
  have h:=abs_le.mp q
  have hh : narrowR*(U:ℝ)=(2:ℝ)^70 := by norm_num [exact_narrow_radius,U]
  have oe : origin j*(U:ℝ)=(shortCenter[j.val]!:ℝ) := by simp [origin,ne_of_gt Box.u_pos]
  have lo:=mul_le_mul_of_nonneg_right h.1 Box.u_pos.le
  have hi:=mul_le_mul_of_nonneg_right h.2 Box.u_pos.le
  simp only [varBox,Box.bound,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast]
  constructor <;> nlinarith only [lo,hi,hh,oe]

noncomputable def v (i : Nat) : ℝ := valAt rootPoint i

private theorem step_bound (f l r i : Nat) (w : Nat→ℝ)
    (h : ∀ j < i, (dbox j).bound (w j))
    (ok : opGuard f l r i=some (dbox i)) :
    (dbox i).bound (exprAt i f l r rootPoint w) := by
  cases f with
  | zero =>
    by_cases hl : l<(if i<1304 then shortQ.size else lit.size)
    · generalize hp : qc i l=q at *
      obtain ⟨n,d⟩:=q
      by_cases hd : 0<d
      · simp [opGuard,hl,hp,hd,guard] at ok
        rw [←ok];simp only [exprAt,hp];exact Box.bound_rat n d hd
      · simp [opGuard,hl,hp,hd,guard] at ok
    · simp [opGuard,hl,guard] at ok
  | succ f =>
    cases f with
    | zero =>
      by_cases hl : l<8
      · simp [opGuard,hl,guard] at ok
        have vv : varIx l=(⟨l,hl⟩:Fin 8) := Fin.ext (Nat.mod_eq_of_lt hl)
        rw [←ok];simp only [exprAt,vv];exact root_vars ⟨l,hl⟩
      · simp [opGuard,hl,guard] at ok
    | succ f =>
      cases f with
      | zero =>
        by_cases hl : l < i <;> by_cases hr : r < i <;> simp [opGuard,hl,hr,guard] at ok
        rw [←ok];exact Box.bound_add (h l hl) (h r hr)
      | succ f =>
        cases f with
        | zero =>
          by_cases hl : l < i <;> simp [opGuard,hl,guard] at ok
          rw [←ok];exact Box.bound_neg (h l hl)
        | succ f =>
          cases f with
          | zero =>
            by_cases hl : l < i <;> by_cases hr : r < i <;> simp [opGuard,hl,hr,guard] at ok
            rw [←ok];exact Box.bound_mul (h l hl) (h r hr)
          | succ f =>
            cases f with
            | zero =>
              by_cases hl : l < i <;> simp [opGuard,hl,guard] at ok
              exact (Box.bound_inv (h l hl) ok).2
            | succ f=>simp [opGuard] at ok

theorem all_material_bounds : ∀ i,i<nRegs→(dbox i).bound (v i) := by
  intro i;induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have ok:=all_guard i hi
    unfold line at ok
    rw [v,valAt.eq_1]
    apply step_bound _ _ _ i _ _ ok
    intro j hj
    simp only [dif_pos hj];exact ih j hj (by omega)

theorem physical_constraints (j : Fin 8) : v (shortOut[j.val]!)=0 := by
  change valAt rootPoint _=0
  rw [old_program_agrees rootPoint _ (out_good j)]
  exact congrFun rootPoint_spec.2 j

theorem raw_next_guard : (-521:ℝ)/10^8 < v idBush ∧ v idBush < (-520:ℝ)/10^8 := by
  have hh:=all_material_bounds idBush (by decide +kernel)
  have gi:=raw_bush_guard
  have lo : (-521:ℝ)*(U:ℝ)<(dbox idBush).lo*(10:ℝ)^8 := by exact_mod_cast gi.1
  have hi : ((dbox idBush).hi:ℝ)*(10:ℝ)^8<(-520:ℝ)*(U:ℝ) := by exact_mod_cast gi.2
  constructor
  · apply (div_lt_iff₀ (by norm_num : (0:ℝ)<10^8)).2
    by_contra! bad
    have b:=mul_le_mul_of_nonneg_right bad Box.u_pos.le
    have z:=mul_le_mul_of_nonneg_right hh.1 (show (0:ℝ)≤10^8 by norm_num)
    nlinarith only [b,z,lo]
  · apply (lt_div_iff₀ (by norm_num : (0:ℝ)<10^8)).2
    by_contra! bad
    have b:=mul_le_mul_of_nonneg_right bad Box.u_pos.le
    have z:=mul_le_mul_of_nonneg_right hh.2 (show (0:ℝ)≤10^8 by norm_num)
    nlinarith only [b,z,hi]
#print axioms physical_constraints
#print axioms all_material_bounds
end ERKPhysical
