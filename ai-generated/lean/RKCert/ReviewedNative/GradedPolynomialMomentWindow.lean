module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
/-! A monic node hull extends a paid initial moment range without
solving any system for its individual masses or nodes. -/
namespace RKResearch.Certified.MomentWindow
open scoped BigOperators
variable {I K : Type*} [Fintype I] [CommRing K]

def eval (x : K) : List K→K
  | []=>0
  | c::p=>c+x*eval x p

def read (v : ℕ→K) (k : ℕ) : List K→K
  | []=>0
  | a::p=>a*v k+read v (k+1) p

def moment (b c : I→K) (k : ℕ) : K:=∑ i,b i*(c i)^k

theorem weighted_eval (b c : I→K) (k : ℕ) (p : List K) :
    (∑ i,b i*(c i)^k*eval (c i) p)=read (moment b c) k p := by
  induction p generalizing k with
  | nil=>simp [eval,read]
  | cons a p ih=>
    simp only [eval,read,←ih k.succ,moment,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem monic_eval (x : K) (p : List K) : eval x (p++[1])=eval x p+x^p.length := by
  induction p with
  | nil=>simp [eval]
  | cons a p ih=>
    simp only [List.cons_append,eval,ih,List.length_cons,pow_succ]
    ring

theorem hull_moment (b c : I→K) (p : List K) (zeros : ∀ i,eval (c i) (p++[1])=0) (k : ℕ) :
    moment b c (k+p.length)= -read (moment b c) k p := by
  apply eq_neg_of_add_eq_zero_left
  rw [←weighted_eval,moment,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  have eq:=zeros i
  rw [monic_eval] at eq
  rw [pow_add]
  calc
    _ = b i*(c i)^k*(eval (c i) p+(c i)^p.length) := by ring
    _ = 0 := by rw [eq,mul_zero]

structure Triple (K : Type*) where
  x : K
  y : K
  z : K

def Triple.atPair (t : Triple K) (u v : K) : K:=t.x*u+t.y*v+t.z
def blend (a : K) (t q : Triple K) : Triple K:=⟨a*t.x+q.x,a*t.y+q.y,a*t.z+q.z⟩
def fold (W : ℕ→Triple K) (k : ℕ) : List K→Triple K
  | []=>⟨0,0,0⟩
  | a::p=>blend a (W k) (fold W (k+1) p)

theorem blend_read (a : K) (t q : Triple K) (u v : K) :
    (blend a t q).atPair u v=a*(t.atPair u v)+q.atPair u v := by
  unfold Triple.atPair blend
  ring

theorem fold_read (W : ℕ→Triple K) (v : ℕ→K) (u t : K) (k : ℕ) (p : List K)
    (ok : ∀ j,k≤j→j<k+p.length→(W j).atPair u t=v j) :
    (fold W k p).atPair u t=read v k p := by
  induction p generalizing k with
  | nil=>simp [fold,read,Triple.atPair]
  | cons a p ih=>
    simp only [fold,read,blend_read]
    rw [ok k (by omega) (by simp)]
    rw [ih (k+1) (fun j lo hi=>ok j (by omega) (by simp only [List.length_cons];omega))]

end RKResearch.Certified.MomentWindow
