module

public import RKCert.ReviewedNative.GradedPolynomialMomentWindow
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MomentWindow
open scoped BigOperators
variable {I K : Type*} [Fintype I] [Field K]

/-- The polynomial data consist of a degree-ten monic hull (its last
coefficient one is implicit) and two degree-at-most-nine interpolants. -/
structure Bank (K : Type*) where
  hull : List K
  front : List K
  rear : List K

def neg (t : Triple K) : Triple K:=⟨-t.x,-t.y,-t.z⟩

theorem neg_read (q : Triple K) (u v : K) : (neg q).atPair u v= -q.atPair u v := by
  unfold Triple.atPair neg
  ring

structure FourRows (K : Type*) where
  W : ℕ→Triple K
  F : ℕ→Triple K
  R : ℕ→Triple K

structure Calibrated (Q : Bank K) (C : FourRows K) : Prop where
  hull_size : Q.hull.length=10
  front_size : Q.front.length≤10
  rear_size : Q.rear.length≤10
  initial : ∀ k,k<8→C.W k=⟨0,0,1/((k+1:ℕ):K)⟩
  eight : C.W 8=⟨1,0,0⟩
  nine : C.W 9=⟨0,1,0⟩
  recurrence : ∀ k,k<3→C.W (k+10)=neg (fold C.W k Q.hull)
  early : ∀ k,k<4→C.F k=fold C.W k Q.front
  late : ∀ k,k<4→C.R k=fold C.W k Q.rear

theorem paid_windows {Q : Bank K} {C : FourRows K} (bill : Calibrated Q C) (b c : I→K)
    (zeros : ∀ i,eval (c i) (Q.hull++[1])=0)
    (paid : ∀ k,k<8→moment b c k=1/((k+1:ℕ):K)) (l : ℕ) (bound : l<13) :
    (C.W l).atPair (moment b c 8) (moment b c 9)=moment b c l := by
  induction l using Nat.strong_induction_on with
  | ind j ih=>
    by_cases small : j<8
    · rw [bill.initial _ small,paid _ small]
      simp [Triple.atPair]
    by_cases a : j=8
    · subst j;rw [bill.eight];simp [Triple.atPair]
    by_cases a9 : j=9
    · subst j;rw [bill.nine];simp [Triple.atPair]
    let k:=j-10
    have eq : j=k+10:=by dsimp [k];omega
    have short : k<3:=by omega
    rw [eq,bill.recurrence k short,neg_read]
    have recur:=hull_moment b c Q.hull zeros k
    rw [bill.hull_size] at recur
    rw [recur]
    congr 1
    apply fold_read
    intro t _ hi
    rw [bill.hull_size] at hi
    exact ih t (by omega) (by omega)

/-- The original vector (mu8,mu9,1) is never zero, irrespective of
whether either of its two actual higher moments vanishes. -/
theorem paid_residual_rows {Q : Bank K} {C : FourRows K} (bill : Calibrated Q C)
    (b c : I→K) (a : K) (zeros : ∀ i,eval (c i) (Q.hull++[1])=0)
    (paid : ∀ k,k<8→moment b c k=1/((k+1:ℕ):K))
    (res : ∀ k,k<4→(∑ i,b i*(c i)^k*(eval (c i) Q.front+a*eval (c i) Q.rear))=0) :
    ∀ k,k<4→(blend a (C.R k) (C.F k)).atPair (moment b c 8) (moment b c 9)=0 := by
  intro k hk
  rw [blend_read,bill.early _ hk,bill.late _ hk,
    fold_read _ (moment b c) _ _ _ _ (fun t _ lt=>paid_windows bill b c zeros paid t (by have l:=bill.rear_size;omega)),
    fold_read _ (moment b c) _ _ _ _ (fun t _ lt=>paid_windows bill b c zeros paid t (by have l:=bill.front_size;omega)),
    ←weighted_eval,←weighted_eval,Finset.mul_sum,←Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl (fun i _=>?_)).trans (res k hk)
  ring

end RKResearch.Certified.MomentWindow
