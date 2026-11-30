module

public import Staircase

@[expose] public section

namespace ERKEndpoint
open Lean.Grind
universe u v

theorem paid_base_14 {I : Type u} {K : Type v} [CommRing K]
    (P : I→Tree→K) (c : I→K) (small : ∀ t,t.order<5→∀i,P i t=(c i)^t.order)
    (b : Nat→StageRead I K) (theta lam : StageRead I K)
    (num : Nat→K) (M : Nat→Nat→K)
    (eta gamma : Nat→K)
    (u kt : K)
    (unMom : ∀ m n,0<n→num n*M (m+1) n=M m (1+n))
    (lfMom : ∀ m n,0<n→M m n-num (m+1)*M (m+1) n=M m (n+1))
    (base : ∀ m,1≤m→m≤5→Pays P (b m) (M m) 6)
    (baseT : theta (fun _ =>1)=0)
    (TAdj : ∀ t,t.order≤6→theta (fun i=>P i t)=0)
    (TLeaf : ∀ f,theta (fun i=>c i*f i)=u*theta f+kt*lam f)
    (lamNull : Pays P lam (fun _=>0) 6)
    (bAdj : ∀ m,1≤m→m≤4→∀ t,t.order≤7→t.order+m≤10→
      b m (fun i=>P i t)=num t.order*(b (m+1) (fun i=>Tree.profile (P i) t)-
        eta m*theta (fun i=>Tree.profile (P i) t)))
    (bLeaf : ∀ m,1≤m→m≤4→∀ f,b m (fun i=>c i*f i)=
      b m f-num (m+1)*b (m+1) f-gamma m*theta f) :
    (∀ m,1≤m→m≤3→Pays P (b m) (M m) 8) ∧ Pays P theta (fun _=>0) 7 := by
  have tn : Pays P theta (fun _=>0) 7 := by
    apply grow_null_even P c 5 7 (by decide) (by decide) small theta lam u kt baseT
      (fun t h=>TAdj t (by omega)) (fun t h=>lamNull t (by omega)) TLeaf
  have b7 (m : Nat) (hm : 1≤m) (h4 : m≤4) : Pays P (b m) (M m) 7 := by
    apply extend_even P c 5 6 (by decide) (by decide) (by decide) small (b m) (b (m+1)) theta
      (M m) (M (m+1)) (num (m+1)) (gamma m) (base m hm (by omega)) (base (m+1) (by omega) (by omega))
      (fun t h=>tn t (by omega)) _ (bLeaf m hm h4) (fun j hj _=>lfMom m j hj)
    intro t ht
    rw [bAdj m hm h4 t (by omega) (by omega),base (m+1) (by omega) (by omega) t ht,tn t (by omega)]
    have h:=unMom m t.order (Tree.order_pos t);grind
  have b8 (m : Nat) (hm : 1≤m) (h3 : m≤3) : Pays P (b m) (M m) 8 := by
    apply extend_even P c 5 7 (by decide) (by decide) (by decide) small (b m) (b (m+1)) theta
      (M m) (M (m+1)) (num (m+1)) (gamma m) (b7 m hm (by omega)) (b7 (m+1) (by omega) (by omega))
      tn _ (bLeaf m hm (by omega)) (fun j hj _=>lfMom m j hj)
    intro t ht
    rw [bAdj m hm (by omega) t ht (by omega),b7 (m+1) (by omega) (by omega) t ht,tn t ht]
    have h:=unMom m t.order (Tree.order_pos t);grind
  exact ⟨b8,tn⟩

#print axioms paid_base_14
end ERKEndpoint
