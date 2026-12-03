module

public import RKCert.ReviewedNative.SDIRK8AcceleratedPaidTrace
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CenteredRead
open ShiftedWords Accelerated
variable {K : Type*} [Field K]

/-- Replacing a mark by a centered mark costs its uncentered insertion
and a copy of the genuinely shorter word. This is an original scalar
word identity, before assigning any physical clock. -/
theorem delete_mark (pre tail : List (Letter K)) (z : K) (n : ℕ) :
    model (pre++(.mark z::tail)) n=model (pre++(.mark 0::tail)) n-z*model (pre++tail) n := by
  induction pre generalizing n with
  | nil=>simp [model]
  | cons l ls ih=>
    cases l with
    | hop t=>simp only [List.cons_append,model,ih,div_eq_mul_inv];ring
    | mark c=>simp only [List.cons_append,model,ih];ring

theorem delete_trace_mark (g t u : K) (pre tail : List (Letter K)) (z : K) :
    trace g t u (pre++(.mark z::tail))=
      trace g t u (pre++(.mark 0::tail))-z*trace g t u (pre++tail) := by
  have cut (a b : List (Letter K)) :
      model (a++((pre++(.mark z::tail))++b)) 1=
        model (a++((pre++(.mark 0::tail))++b)) 1-z*model (a++((pre++tail)++b)) 1 := by
    simpa only [List.append_assoc,List.cons_append] using delete_mark (a++pre) (tail++b) z 1
  unfold trace
  rw [cut,cut,cut,cut]
  ring

structure Window (K : Type*) where
  pre : List (Letter K)
  gap : List (Letter K)
  tail : List (Letter K)

def Window.read (W : Window K) (g t u : K) (a b : List (Letter K)) :=
  trace g t u (W.pre++(a++(W.gap++(b++W.tail))))

theorem Window.left (W : Window K) (g t u a : K) (b : List (Letter K)) :
    W.read g t u [.mark a] b=W.read g t u [.mark 0] b-a*W.read g t u [] b :=
  delete_trace_mark g t u W.pre (W.gap++(b++W.tail)) a

theorem Window.right (W : Window K) (g t u b : K) (a : List (Letter K)) :
    W.read g t u a [.mark b]=W.read g t u a [.mark 0]-b*W.read g t u a [] := by
  simpa only [Window.read,List.singleton_append,List.nil_append,List.append_assoc] using
    delete_trace_mark g t u (W.pre++(a++W.gap)) W.tail b

def Window.denom (W : Window K) (g t u : K) := W.read g t u [] [.hop g]
def Window.front (W : Window K) (g t u : K) := W.read g t u [.mark 0] [.hop g]
def Window.rear (W : Window K) (g t u : K) := W.read g t u [.hop g] [.mark 0]
def Window.gate (W : Window K) (g t u : K) :=
  let d:=W.denom g t u
  let a:=W.front g t u
  let b:=W.rear g t u
  d^2*W.read g t u [.mark 0] [.mark 0]-
    d*(a*W.read g t u [] [.mark 0]+b*W.read g t u [.mark 0] [])+a*b*W.read g t u [] []

structure Window.Paid (W : Window K) (g t u a b : K) : Prop where
  one : W.front g t u=a*W.denom g t u
  two : W.rear g t u=b*W.denom g t u
  joint : W.gate g t u=0

/-- There is no need to divide by the common shorter reading, which
may vanish outside a separately proved noncancellation chart. -/
theorem Window.clear (W : Window K) (g t u a b : K)
    (d : W.read g t u [.hop g] []=W.denom g t u)
    (za : W.read g t u [.mark a] [.hop g]=0)
    (zb : W.read g t u [.hop g] [.mark b]=0)
    (zab : W.read g t u [.mark a] [.mark b]=0) : W.Paid g t u a b := by
  rw [W.left] at za
  rw [W.right,d] at zb
  have aeq : W.front g t u=a*W.denom g t u:=sub_eq_zero.mp za
  have beq : W.rear g t u=b*W.denom g t u:=sub_eq_zero.mp zb
  rw [W.left,W.right g t u b [.mark 0],W.right g t u b []] at zab
  refine ⟨aeq,beq,?_⟩
  dsimp only [Window.gate]
  rw [aeq,beq]
  linear_combination (W.denom g t u)^2*zab

end RKResearch.Certified.Graded.DepthEight.CenteredRead
