module

public import D13Evaluation

@[expose] public section

namespace D13RationalRoot

def fn (i : Nat) := opcode i/(16384*16384)
def srcL (i : Nat) := opcode i/16384%16384
def srcR (i : Nat) := opcode i%16384

private theorem step (x : V8) (i : Nat) :
    value x i=expr (fn i) (srcL i) (srcR i) x (fun j => if _hj : j < i then value x j else 0) := by
  rw [value.eq_1]; rfl

theorem step_const (x : V8) {i l : Nat} (f : fn i=0) (a : srcL i=l) :
    value x i=((shortQ[l]!.1:ℝ)/(shortQ[l]!.2:ℝ)) := by
  have z := step x i
  rw [f,a] at z
  exact z

theorem step_var (x : V8) {i l : Nat} (f : fn i=1) (a : srcL i=l) :
    value x i=x (varIx l) := by
  have z := step x i
  rw [f,a] at z
  exact z

theorem step_add (x : V8) {i l r : Nat} (f : fn i=2) (a : srcL i=l) (b : srcR i=r)
    (l0 : l < i) (r0 : r < i) : value x i=value x l+value x r := by
  have z := step x i
  rw [f,a,b] at z
  simpa only [expr,dif_pos l0,dif_pos r0] using z

theorem step_neg (x : V8) {i l : Nat} (f : fn i=3) (a : srcL i=l)
    (l0 : l < i) : value x i= -(value x l) := by
  have z := step x i
  rw [f,a] at z
  simpa only [expr,dif_pos l0] using z

theorem step_mul (x : V8) {i l r : Nat} (f : fn i=4) (a : srcL i=l) (b : srcR i=r)
    (l0 : l < i) (r0 : r < i) : value x i=value x l*value x r := by
  have z := step x i
  rw [f,a,b] at z
  simpa only [expr,dif_pos l0,dif_pos r0] using z

theorem step_inv (x : V8) {i l : Nat} (f : fn i=5) (a : srcL i=l)
    (l0 : l < i) : value x i=(value x l)⁻¹ := by
  have z := step x i
  rw [f,a] at z
  simpa only [expr,dif_pos l0] using z

end D13RationalRoot
