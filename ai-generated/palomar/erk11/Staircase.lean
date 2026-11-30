module

public import EvenAdvance

@[expose] public section
namespace ERKEndpoint
open Lean.Grind
universe u v
abbrev StageRead (I : Type u) (K : Type v) := (I→K)→K

/-- A shared grade-six leakage, a null moment, and scalar quadrature imply a
genuine weighted readout on every low tree. -/
theorem ground_one_mode {I : Type u} {K : Type v} [CommRing K]
    (P : I→Tree→K) (q : Readout I K) (c H : I→K) (e : Tree→K)
    (mu : Nat→K) (p : Nat)
    (phys : ∀ t,t.order≤p → ∀ i,Tree.profile (P i) t=(c i)^(t.order-1)+e t*H i)
    (scalar : ∀ n,0<n → n≤p → q.read (fun i => (c i)^(n-1))=mu n)
    (kill : q.read H=0) : Pays P q.read mu p := by
  intro t ht
  have ev : (fun i=>Tree.profile (P i) t)=(fun i=>(c i)^(t.order-1)+e t*H i) := funext (phys t ht)
  rw [ev,q.add,q.scale,kill,scalar t.order (Tree.order_pos t) ht];grind

/-- The exact paid 14/15/16 hierarchy, extracted from a bounded list of physical
linear adjoints, signed nulls and interpolation identities. All nonunary trees above
the base six are proved here; none are assumed as grade-seven or higher conditions. -/
theorem staircase_14_15_16 {I : Type u} {K : Type v} [CommRing K]
    (P : I→Tree→K) (c : I→K) (small : ∀ t,t.order<5→∀i,P i t=(c i)^t.order)
    (b p r : Nat→StageRead I K) (theta lam dx dy : StageRead I K)
    (num : Nat→K) (M : Nat→Nat→K)
    (eta gamma delta15 delta16 alpha15 alpha16 : Nat→K)
    (u x y kt kx ky ea eb : K)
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
      b m f-num (m+1)*b (m+1) f-gamma m*theta f)
    (xBase : dx (fun _=>1)=0)
    (xAdj : ∀ t,dx (fun i=>P i t)=num t.order*ea*theta (fun i=>Tree.profile (P i) t))
    (xLeaf : ∀ f,dx (fun i=>c i*f i)=x*dx f+kx*theta f)
    (pRow : ∀ m f,p m f=b m f+alpha15 m*dx f)
    (pAdj : ∀ m,1≤m→m≤2→∀ t,p m (fun i=>P i t)=num t.order*b (m+1) (fun i=>Tree.profile (P i) t))
    (pLeaf : ∀ m,1≤m→m≤2→∀ f,p m (fun i=>c i*f i)=
      p m f-num (m+1)*p (m+1) f-delta15 m*dx f)
    (yBase : dy (fun _=>1)=0)
    (yAdj : ∀ t,dy (fun i=>P i t)=num t.order*eb*dx (fun i=>Tree.profile (P i) t))
    (yLeaf : ∀ f,dy (fun i=>c i*f i)=y*dy f+ky*dx f)
    (rRow : ∀ m f,r m f=p m f+alpha16 m*dy f)
    (rAdj : ∀ t,r 1 (fun i=>P i t)=num t.order*p 2 (fun i=>Tree.profile (P i) t))
    (rLeaf : ∀ f,r 1 (fun i=>c i*f i)=r 1 f-num 2*r 2 f-delta16 1*dy f) :
    (∀ m,1≤m→m≤3→Pays P (b m) (M m) 8) ∧
    (∀ m,1≤m→m≤2→Pays P (p m) (M m) 9) ∧ Pays P (r 1) (M 1) 10 := by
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
  have xn : Pays P dx (fun _=>0) 8 := by
    apply grow_null_even P c 5 8 (by decide) (by decide) small dx theta x kx xBase _ (fun t h=>tn t (by omega)) xLeaf
    intro t ht;rw [xAdj,tn t (by omega)];grind
  have p8 (m : Nat) (hm : 1≤m) (h3 : m≤3) : Pays P (p m) (M m) 8 := by
    intro t h;rw [pRow,b8 m hm h3 t h,xn t h];grind
  have p9 (m : Nat) (hm : 1≤m) (h2 : m≤2) : Pays P (p m) (M m) 9 := by
    apply extend_even P c 5 8 (by decide) (by decide) (by decide) small (p m) (p (m+1)) dx
       (M m) (M (m+1)) (num (m+1)) (delta15 m) (p8 m hm (by omega)) (p8 (m+1) (by omega) (by omega))
       xn _ (pLeaf m hm h2) (fun j hj _ => lfMom m j hj)
    intro t ht;rw [pAdj m hm h2,b8 (m+1) (by omega) (by omega) t ht,unMom m t.order (Tree.order_pos t)]
  have yn : Pays P dy (fun _=>0) 9 := by
    apply grow_null_even P c 5 9 (by decide) (by decide) small dy dx y ky yBase _ (fun t h=>xn t (by omega)) yLeaf
    intro t ht;rw [yAdj,xn t (by omega)];grind
  have r9 (m : Nat) (hm : 1≤m) (h2 : m≤2) : Pays P (r m) (M m) 9 := by
    intro t h;rw [rRow,p9 m hm h2 t h,yn t h];grind
  refine ⟨b8,p9,?_⟩
  apply extend_even P c 5 9 (by decide) (by decide) (by decide) small (r 1) (r 2) dy
    (M 1) (M 2) (num 2) (delta16 1) (r9 1 (by decide) (by decide)) (r9 2 (by decide) (by decide))
    yn _ rLeaf (fun j hj _ =>lfMom 1 j hj)
  intro t ht;rw [rAdj,p9 2 (by decide) (by decide) t ht];exact unMom 1 t.order (Tree.order_pos t)
#print axioms ground_one_mode
#print axioms staircase_14_15_16
end ERKEndpoint
