module

public import Endpoint
public import PrefixRankAlgebra

@[expose] public section

namespace ERK11HighInduction
open Lean.Grind ERKEndpoint ERK11PrefixRank
variable {K : Type} [CommRing K]

/-- A normalized derivative is nominal once every proper child primitive
at that physical stage was known exactly. -/
theorem profile_of_small (P : Tree→K) (c : K) (t : Tree) (h : ∀ s,s.order<t.order→P s=c^s.order) :
    Tree.profile P t=c^(t.order-1) := by
  induction t with
  | leaf => simp [Tree.profile,Tree.order];grind
  | graft a b ia _ =>
    have ha := a.order_pos
    have hb := b.order_pos
    have hA : ∀ s,s.order<a.order→P s=c^s.order := by
      intro s hs
      exact h s (by simp only [Tree.order];omega)
    have hB : P b=c^b.order := h b (by simp only [Tree.order];omega)
    rw [Tree.profile,ia hA,hB,←Lean.Grind.Semiring.pow_add]
    have e : (a.order-1)+b.order=(.graft a b : Tree).order-1 := by
      simp only [Tree.order]
      omega
    rw [e]

private theorem sumN_congr (n : Nat) (f g : Nat→K) (h : ∀ i<n,f i=g i) :
    sumN n f=sumN n g := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sumN,sumN,ih (fun i hi=>h i (by omega)),h n (by omega)]

private theorem sumN_scaled (n : Nat) (f : Nat→K) (c : K) :
    sumN n (fun i=>f i*c)=sumN n f*c := by
  induction n with
  | zero=>simp only [sumN];grind
  | succ n ih=>simp only [sumN,ih];grind

/-- Chronological high-bank induction. The old decoder provides its
already paid own primitive and differentiated reads. The real physical
high sends are not inferred from a quotient: their literal drive is
an independent hypothesis. With it, no second small leakage mode can
appear at any high receiver. -/
theorem full_high_one_mode
    (N : Nat) (P : Nat→Tree→K) (clk L Ld H : Nat→K) (T : Nat→Nat→K)
    (h : K) (num : Nat→K) (leak : Tree→K) (own deriv : Nat→Tree→K)
    (small : ∀ t,t.order<5→leak t=0)
    (flow : ∀ i<N,∀ t : Tree,t.order≤5 →
      P i t=own i t+sumN i (fun j=>T i j*((num t.order)*Tree.profile (P j) t-deriv j t)))
    (ho : ∀ i<N,∀ t : Tree,t.order≤5→own i t=(clk i)^t.order+h*L i*leak t)
    (hd : ∀ i<N,∀ t : Tree,t.order≤5→deriv i t=(num t.order)*(clk i)^(t.order-1)+Ld i*leak t)
    (drive : ∀ i<N,sumN i (fun j=>T i j*Ld j)=h*(L i-H i)) :
    ∀ i<N,∀ t : Tree,t.order≤5→P i t=(clk i)^t.order+h*H i*leak t := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi t ht
    have prior (j : Nat) (hj:j<i) : Tree.profile (P j) t=(clk j)^(t.order-1) := by
      apply profile_of_small
      intro s hs
      have h5 : s.order<5 := by omega
      rw [ih j hj (by omega) s (by omega),small s h5]
      grind
    have loan :
        sumN i (fun j=>T i j*((num t.order)*Tree.profile (P j) t-deriv j t))=
        sumN i (fun j=>(T i j*Ld j)*(-leak t)) := by
      apply sumN_congr
      intro j hj
      rw [prior j hj,hd j (by omega) t ht]
      grind
    rw [flow i hi t ht,ho i hi t ht,loan,sumN_scaled,drive i hi]
    grind

#print axioms profile_of_small
#print axioms full_high_one_mode
/-- Through six, the only rooted profile that can carry the mode is a
single size-five child. This definition does not identify ordered grafts
up to permutation. -/
def profileAmplitude (e : Tree→K) : Tree→K
  | .graft .leaf b=>e b
  | _=>0

theorem profile_small_mode (P : Tree→K) (c H : K) (e : Tree→K)
    (small : ∀ t,t.order<5→e t=0)
    (mode : ∀ t,t.order≤5→P t=c^t.order+e t*H)
    (t : Tree) (ht:t.order≤6) :
    Tree.profile P t=c^(t.order-1)+profileAmplitude e t*H := by
  cases t with
  | leaf=>simp [Tree.profile,Tree.order,profileAmplitude];grind
  | graft a b =>
    have hb := b.order_pos
    cases a with
    | leaf =>
      have h : b.order≤5 := by simp only [Tree.order] at ht;omega
      have et : (.graft .leaf b : Tree).order-1=b.order := by simp [Tree.order] <;> omega
      rw [et,Tree.profile,Tree.profile,profileAmplitude,mode b h]
      grind
    | graft a d =>
      let u := (.graft a d : Tree)
      have h : u.order+b.order≤6 := ht
      have hu : 2≤u.order := by
        have ha:=a.order_pos
        have hd:=d.order_pos
        simp only [u,Tree.order]
        omega
      have hB : b.order<5 := by omega
      have hA : u.order≤5 := by omega
      have p : Tree.profile P u=c^(u.order-1) :=
        profile_of_small P c u (fun t ht=>by rw [mode t (by omega),small t (by omega)];grind)
      change Tree.profile P (.graft u b)=c^((.graft u b : Tree).order-1)+0*H
      rw [Tree.profile,p,mode b (by omega),small b hB]
      have hz : (u.order-1)+b.order=(.graft u b : Tree).order-1 := by
        simp only [Tree.order]
        omega
      calc
        _=c^(u.order-1)*c^b.order := by grind
        _=_ := by rw [←Lean.Grind.Semiring.pow_add,hz];grind

#print axioms profile_small_mode
end ERK11HighInduction
