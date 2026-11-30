module

public import Init

@[expose] public section

namespace ERKEndpoint
open Lean.Grind
universe u v

/-- Ordered Butcher grafts; no permutation assumptions are needed for the conclusion. -/
inductive Tree where
  | leaf
  | graft (base branch : Tree)
deriving Repr, DecidableEq

namespace Tree
def order : Tree → Nat
  | .leaf => 1
  | .graft b t => b.order + t.order
def kids : Tree → List Tree
  | .leaf => []
  | .graft b t => t :: b.kids
def node : List Tree → Tree
  | [] => .leaf
  | s::ss => .graft (node ss) s
@[simp] theorem node_kids (t : Tree) : node t.kids = t := by
  induction t with
  | leaf => rfl
  | graft b t ih _ => simp [kids, node, ih]
def mass : List Tree → Nat
  | [] => 0
  | t::ts => t.order + mass ts
@[simp] theorem mass_append (a b : List Tree) : mass (a++b)=mass a+mass b := by
  induction a with
  | nil => simp [mass]
  | cons t ts ih => simp only [List.cons_append, mass, ih]; omega
@[simp] theorem mass_replicate (n : Nat) : mass (List.replicate n .leaf)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, mass, order, ih]; omega
@[simp] theorem order_node (ts : List Tree) : (node ts).order=1+mass ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [node, order, ih, mass]; omega
theorem order_pos (t : Tree) : 0<t.order := by
  induction t with
  | leaf => decide
  | graft b t ih jh => simp only [order]; omega

/-- A derivative on an active stage is the product of its normalized child primitives. -/
def profile {K : Type u} [CommRing K] (P : Tree → K) : Tree → K
  | .leaf => 1
  | .graft b t => profile P b * P t

def forest {K : Type u} [CommRing K] (P : Tree → K) : List Tree → K
  | [] => 1
  | t::ts => P t * forest P ts
@[simp] theorem profile_node {K : Type u} [CommRing K] (P : Tree → K) (cs : List Tree) :
    profile P (node cs) = forest P cs := by
  induction cs with
  | nil => rfl
  | cons t ts ih => simp only [node, profile, forest, ih]; grind
@[simp] theorem forest_append {K : Type u} [CommRing K] (P : Tree → K) (a b : List Tree) :
    forest P (a++b)=forest P a * forest P b := by
  induction a with
  | nil => simp [forest]; grind
  | cons t ts ih => simp only [List.cons_append, forest, ih]; grind
@[simp] theorem forest_leaves {K : Type u} [CommRing K] (P : Tree → K) (n : Nat) :
    forest P (List.replicate n .leaf) = P .leaf ^ n := by
  induction n with
  | zero => simp [forest]; grind
  | succ n ih => simp only [List.replicate_succ, forest, ih]; grind

private theorem splitMem {α : Type u} {x : α} {cs : List α} (h : x ∈ cs) :
    ∃ a b, cs=a++x::b := by
  induction cs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with h | h
    · subst y; exact ⟨[],ys,rfl⟩
    · obtain ⟨a,b,e⟩ := ih h
      exact ⟨y::a,b,by simp [e]⟩

private theorem outerCases (k : Nat) (hk : 0<k) (cs : List Tree)
    (large : ∀ t ∈ cs, k≤t.order) (hm : mass cs ≤ 2*k) :
    cs=[] ∨ (∃ t, cs=[t]) ∨ (∃ a b, cs=[a,b] ∧ a.order=k ∧ b.order=k) := by
  cases cs with
  | nil => exact Or.inl rfl
  | cons a ats =>
    cases ats with
    | nil => exact Or.inr (Or.inl ⟨a,rfl⟩)
    | cons b bs =>
      have ha := large a (by simp)
      have hb := large b (by simp)
      cases bs with
      | nil =>
        simp only [mass] at hm
        exact Or.inr (Or.inr ⟨a,b,rfl,by omega,by omega⟩)
      | cons c cs =>
        have hc := large c (by simp)
        simp only [mass] at hm
        omega
end Tree

/-- Only finite-output linearity is used. The domain may be restricted to the true physical
support: P(i,t) may still depend on all rough internal stages of the original tableau. -/
structure Readout (I : Type u) (K : Type v) [CommRing K] where
  read : (I → K) → K
  add : ∀ f g, read (fun i => f i+g i) = read f+read g
  scale : ∀ a f, read (fun i => a * f i) = a * read f

/-- Scalar lifting of the ordinary common-defect cross term from finitely many
first-shift moments. This works on signed supports, including repeated clocks. -/
theorem crossFromShift {I : Type u} {K : Type v} [CommRing K]
    (b p : (I→K)→K) (c H : I→K) (k : Nat)
    (link : ∀ f, b (fun i => c i*f i) = b f-p f)
    (zero : b H=0) (mom : ∀ j, j<k → p (fun i => (c i)^j *H i)=0) :
    b (fun i => (c i)^k *H i)=0 := by
  have aux : ∀ j, j≤k → b (fun i => (c i)^j *H i)=0 := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : (fun i => (c i)^0 * H i) = H := funext (fun i => by grind)
      rw [e]; exact zero
    | succ j ih =>
      intro hj
      have he : (fun i => (c i)^(j+1)*H i) = (fun i => c i*((c i)^j*H i)) :=
        funext (fun i => by grind)
      rw [he,link,ih (by omega),mom j (by omega)]
      grind
  exact aux k (by omega)

/-- Full rooted first-shift-to-ordinary bridge at odd order 2k+1.
For the 17-stage construction k=5.  P(i,t) means |t| times the physical incoming row on
the normalized derivative of t.  The hypotheses are the exact linear adjoint bA=p and
leaf link bC=b-p, endpoint scalar moments, and a one-mode physical leakage equation.
No individual ordinary order conditions except the constant and two scalar moments
are assumed. -/
theorem shiftedToOrdinary {I : Type u} {K : Type v} [CommRing K]
    (b : Readout I K) (p : (I→K)→K) (c H : I→K) (P : I→Tree→K)
    (err : Tree→K) (k : Nat) (hk : 2≤k) (castN mu0 mu1 : Nat→K)
    (base : b.read (fun _ => 1) = mu0 1)
    (small : ∀ t, t.order<k → ∀ i, P i t=(c i)^t.order)
    (mode : ∀ t, t.order=k → ∀ i, P i t=(c i)^k+err t*H i)
    (known : ∀ t, t.order≤2*k → p (fun i => Tree.profile (P i) t)=mu1 t.order)
    (adj : ∀ t, b.read (fun i => P i t) =
      castN t.order * p (fun i => Tree.profile (P i) t))
    (leafLink : ∀ f, b.read (fun i => c i*f i)=b.read f-p f)
    (unaryMom : ∀ n, 0<n → n≤2*k → castN n*mu1 n=mu0 (1+n))
    (leafMom : ∀ n, 0<n → n≤2*k → mu0 n-mu1 n=mu0 (1+n))
    (scalar : b.read (fun i => (c i)^(2*k))=mu0 (1+2*k))
    (cross : b.read (fun i => (c i)^k*H i)=0)
    (square : b.read (fun i => H i*H i)=0) :
    ∀ t, t.order≤2*k+1 → b.read (fun i => Tree.profile (P i) t)=mu0 t.order := by
  have pLeaf (i : I) : P i .leaf=c i := by
    have q := small .leaf (by simp only [Tree.order]; omega) i
    simp only [Tree.order] at q
    grind
  have strong : ∀ n t, t.order=n → n≤2*k+1 →
      b.read (fun i => Tree.profile (P i) t)=mu0 t.order := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t hn htop
      let cs := t.kids
      have et : Tree.node cs=t := Tree.node_kids t
      have hn' : 1+Tree.mass cs=n := by simpa [←et] using hn
      by_cases short : ∃ s ∈ cs, s.order<k
      · obtain ⟨s,hs,hsz⟩ := short
        obtain ⟨a,z,hcs⟩ := Tree.splitMem hs
        let prev := Tree.node (List.replicate (s.order-1) Tree.leaf ++ a ++ z)
        have sn := Tree.order_pos s
        have len : 1+prev.order=t.order := by
          rw [←et,hcs]
          simp only [prev,Tree.order_node,Tree.mass_append,Tree.mass_replicate,Tree.mass]
          omega
        have hr : b.read (fun i => Tree.profile (P i) prev)=mu0 prev.order :=
          ih prev.order (by omega) prev rfl (by omega)
        have eqv : (fun i => Tree.profile (P i) t) =
            (fun i => c i*Tree.profile (P i) prev) := by
          funext i; rw [←et,hcs]
          simp only [prev,Tree.profile_node,Tree.forest_append,Tree.forest_leaves,
            Tree.forest,small s hsz i,pLeaf]
          have hs' : s.order=(s.order-1)+1 := by omega
          rw [hs'] at *
          grind
        rw [eqv,leafLink,hr,known prev (by omega),leafMom prev.order (Tree.order_pos prev) (by omega),len]
      · have big : ∀ s ∈ cs, k≤s.order := by
          intro s h
          by_cases hh : s.order<k
          · exact False.elim (short ⟨s,h,hh⟩)
          · omega
        rcases Tree.outerCases k (by omega) cs big (by omega) with h0 | h1 | h2
        · rw [←et,h0]; exact base
        · obtain ⟨s,he⟩ := h1
          have sz : s.order≤2*k := by rw [he] at hn'; simp only [Tree.mass] at hn'; omega
          rw [←et,he,Tree.order_node]
          simp only [Tree.profile_node,Tree.forest,Tree.mass,Nat.add_zero]
          have evs : (fun i => P i s*1)=(fun i => P i s) := funext (fun i => by grind)
          rw [evs,adj,known s sz,unaryMom s.order (Tree.order_pos s) sz]
        · obtain ⟨s,r,he,hs,hr⟩ := h2
          have eqv : (fun i => Tree.profile (P i) t) =
              (fun i => ((c i)^(2*k)+(err s+err r)*((c i)^k*H i))+
                  (err s*err r)*(H i*H i)) := by
            funext i; rw [←et,he,Tree.profile_node]
            simp only [Tree.forest,mode s hs i,mode r hr i]
            have hu : 2*k=k+k := by omega
            rw [hu, Lean.Grind.Semiring.pow_add]
            grind
          rw [eqv,b.add,b.add,b.scale,b.scale,scalar,cross,square]
          have ot : t.order=1+2*k := by
            rw [←et,he,Tree.order_node]; simp only [Tree.mass,hs,hr]; omega
          rw [ot]; grind
  exact fun t ht => strong t.order t rfl ht

#print axioms crossFromShift
#print axioms shiftedToOrdinary
end ERKEndpoint
