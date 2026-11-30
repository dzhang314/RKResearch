module

public import Endpoint
public import RKResearch.OrderConditions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ERKEndpoint.Reviewed
open scoped Matrix
open RKResearch
variable {I J K : Type*} [Fintype I] [Fintype J] [Field K] [CharZero K]

def toRK : Tree → FiniteRootedTree
  | .leaf => .leaf
  | .graft b s => .butcherProduct (toRK b) (toRK s)
def fromRK : FiniteRootedTree → Tree
  | .leaf => .leaf
  | .butcherProduct b s => .graft (fromRK b) (fromRK s)
@[simp] theorem to_from (t : FiniteRootedTree) : toRK (fromRK t)=t := by
  induction t with
  | leaf => rfl
  | butcherProduct b s hb hs => simp [fromRK,toRK,hb,hs]
theorem ord (t : Tree) : ((toRK t).order:ℕ)=t.order := by
  induction t with
  | leaf => rfl
  | graft b s hb hs => simp only [toRK,FiniteRootedTree.order,PNat.add_coe,Tree.order,hb,hs]

def norm (A : Matrix I I K) (t : FiniteRootedTree) (i : I) : K :=
  (t.forestFactorial:ℕ) * Φ t A i

def incoming (A : Matrix I I K) (i : I) (t : FiniteRootedTree) : K :=
  (t.factorial:ℕ) * (A *ᵥ Φ t A) i

theorem profile_eq (A : Matrix I I K) (i : I) (t : Tree) :
    Tree.profile (fun s => incoming A i (toRK s)) t=norm A (toRK t) i := by
  induction t with
  | leaf => simp [Tree.profile,toRK,norm,FiniteRootedTree.forestFactorial]
  | graft b s ih _ =>
    rw [Tree.profile,ih]
    simp only [incoming,toRK,norm,FiniteRootedTree.forestFactorial,
      FiniteRootedTree.factorial,PNat.mul_coe,Nat.cast_mul,Φ,Pi.mul_apply]
    ring

def weighted (b : J→K) (f : J→K) := ∑ j, b j*f j

def out (b : J→K) : Readout J K where
  read := weighted b
  add f g := by simp only [weighted,mul_add,Finset.sum_add_distrib]
  scale a f := by simp only [weighted,Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

def moments (n : ℕ) : K := 1/(n:K)
def beta (n : ℕ) : K := 1/((n:K)*((n:K)+1))

/-- A direct physical finite tableau theorem: s lists the active coordinates; bs,ps are
their two readouts, while A may access any rough stage. The result is the reviewed
RKResearch.HasOrder, not an ordered-tree surrogate or a polynomial quadrature test. -/
theorem hasOrder_of_shifted_endpoint
    (A : Matrix I I K) (b : I→K) (s : J→I) (bs ps c H : J→K)
    (e : FiniteRootedTree→K) (k : ℕ) (hk : 2≤k)
    (support : ∀ f : I→K, b ⬝ᵥ f=weighted bs (fun j => f (s j)))
    (adjoint : ∀ f : I→K, b ⬝ᵥ (A *ᵥ f)=weighted ps (fun j => f (s j)))
    (link : ∀ j, ps j=bs j*(1-c j))
    (mass : weighted bs (fun _ => 1)=1)
    (small : ∀ t : FiniteRootedTree, (t.order:ℕ)<k → ∀ j, incoming A (s j) t=(c j)^(t.order:ℕ))
    (mode : ∀ t : FiniteRootedTree, (t.order:ℕ)=k → ∀ j, incoming A (s j) t=(c j)^k+e t*H j)
    (shift : ∀ t : FiniteRootedTree, (t.order:ℕ)≤2*k →
      weighted ps (fun j => norm A t (s j))=beta (t.order:ℕ))
    (scalar : weighted bs (fun j => (c j)^(2*k))=moments (1+2*k))
    (cross : weighted bs (fun j => (c j)^k*H j)=0)
    (square : weighted bs (fun j => H j*H j)=0) : HasOrder (2*k+1) A b := by
  let P : J→Tree→K := fun j t => incoming A (s j) (toRK t)
  have hp (t : Tree) : (fun j => Tree.profile (P j) t)=(fun j => norm A (toRK t) (s j)) :=
    funext (fun j => profile_eq A (s j) t)
  have hkn (t : Tree) (h : t.order≤2*k) : weighted ps (fun j => Tree.profile (P j) t)=beta t.order := by
    rw [hp,←ord]; exact shift _ (by simpa [ord] using h)
  have had (t : Tree) : (out bs).read (fun j => P j t) =
      (t.order:K)*weighted ps (fun j => Tree.profile (P j) t) := by
    rw [hp]
    change weighted bs (fun j => ((toRK t).factorial:ℕ)*(A *ᵥ Φ (toRK t) A) (s j))=_
    rw [show weighted bs (fun j => (((toRK t).factorial:ℕ):K)*(A *ᵥ Φ (toRK t) A) (s j))=
      (((toRK t).factorial:ℕ):K)*weighted bs (fun j => (A *ᵥ Φ (toRK t) A) (s j)) from (out bs).scale _ _]
    rw [←support,adjoint]
    simp only [norm]
    rw [show weighted ps (fun j => (((toRK t).forestFactorial:ℕ):K)*Φ (toRK t) A (s j))=
      (((toRK t).forestFactorial:ℕ):K)*weighted ps (fun j => Φ (toRK t) A (s j)) from (out ps).scale _ _]
    simp only [FiniteRootedTree.factorial,PNat.mul_coe,Nat.cast_mul,ord]; ring
  have hl (f : J→K) : (out bs).read (fun j => c j*f j)=(out bs).read f-weighted ps f := by
    change (∑ j,bs j*(c j*f j))=(∑ j,bs j*f j)-(∑ j,ps j*f j)
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; rw [link]; ring
  have hmuU (n : ℕ) (hn : 0<n) (_ : n≤2*k) : (n:K)*beta n=moments (1+n) := by
    have h0 : (n:K)≠0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ((n:K)+1)≠0 := by exact_mod_cast (show n+1≠0 by omega)
    simp only [beta,moments,Nat.cast_add,Nat.cast_one,add_comm (1:K)]
    field_simp <;> ring
  have hmuL (n : ℕ) (hn : 0<n) (_ : n≤2*k) : (moments n:K)-beta n=moments (1+n) := by
    have h0 : (n:K)≠0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ((n:K)+1)≠0 := by exact_mod_cast (show n+1≠0 by omega)
    simp only [beta,moments,Nat.cast_add,Nat.cast_one,add_comm (1:K)]
    field_simp <;> ring
  have all := shiftedToOrdinary (out bs) (weighted ps) c H P (fun t => e (toRK t)) k hk
    (fun n => (n:K)) moments beta (by simpa [out,moments] using mass)
    (fun t h j => by simpa [P,ord] using small (toRK t) (by simpa [ord] using h) j)
    (fun t h j => mode (toRK t) (by simpa [ord] using h) j) hkn had hl hmuU hmuL scalar cross square
  intro t ht
  have ho (t : FiniteRootedTree) : (fromRK t).order=(t.order:ℕ) := by
    simpa only [to_from] using (ord (fromRK t)).symm
  have q := all (fromRK t) (by simpa [ho] using ht)
  rw [hp,ho,to_from] at q
  change weighted bs (fun j => (((t.forestFactorial:ℕ):K)*Φ t A (s j)))=1/((t.order:ℕ):K) at q
  rw [show weighted bs (fun j => (((t.forestFactorial:ℕ):K)*Φ t A (s j)))=
      (((t.forestFactorial:ℕ):K)*weighted bs (fun j => Φ t A (s j))) from (out bs).scale _ _,
    ←support] at q
  have hn : (((t.order:ℕ):K))≠0 := Nat.cast_ne_zero.mpr t.order.ne_zero
  simp only [FiniteRootedTree.factorial,PNat.mul_coe,Nat.cast_mul,mul_assoc]
  rw [q]; field_simp
#print axioms hasOrder_of_shifted_endpoint
end ERKEndpoint.Reviewed
