module

public import RKCert.ReviewedNative.RootedTreeHalfBankActual
public import Mathlib.Algebra.Module.Submodule.Basic

@[expose] public section

/-! A concrete coordinate fit buys the span premise of a two-sided bank.
It is not necessary to prove independence of the stored generators. -/
namespace RKResearch.Certified.RootedTreeHalfBank

open scoped BigOperators
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

def Fits {ι : Type*} [Fintype ι] (b : ι→V) (x : V) : Prop :=
  ∃ c : ι→R,x=∑ i,c i • b i

theorem fit_mem {ι : Type*} [Fintype ι] (b : ι→V) {x : V} (h : Fits (R:=R) b x) :
    x∈Submodule.span R (Set.range b) := by
  obtain ⟨c,rfl⟩ := h
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem Fits.map {ι : Type*} [Fintype ι] {b : ι→V} {x : V} (h : Fits (R:=R) b x)
    (f : V→ₗ[R]W) : Fits (R:=R) (fun i=>f (b i)) (f x) := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨c,by simp only [map_sum,map_smul]⟩

structure Fitted (p k : Nat) (v0 : V) (f : Nat→Join R V) where
  lowCount : Nat→Nat
  highCount : Nat→Nat
  low (n : Nat) : Fin (lowCount n)→V
  high (n : Nat) : Fin (highCount n)→Row R V
  cutoff_pos : 0<k
  order_bound : p≤2*k+1
  leaf : v0∈Set.range (low 1)
  low_join : ∀ i j,0<i→0<j→i+j≤p→i+j≤k→ ∀ a b,
    Fits (R:=R) (low (i+j)) (f j (low i a) (low j b))
  boundary : ∀ i j,0<i→0<j→i+j≤p→k<i+j→i≤k→j≤k→∀ t a b,
    high (i+j) t (f j (low i a) (low j b))=0
  later_left : ∀ i j,0<i→0<j→i+j≤p→k<i→j≤k→∀ t b,
    Fits (R:=R) (high i) (pullLeft (f j) (high (i+j) t) (low j b))
  later_right : ∀ i j,0<i→0<j→i+j≤p→i≤k→k<j→∀ t a,
    Fits (R:=R) (high j) (pullRight (f j) (high (i+j) t) (low i a))

def Fitted.bank {p k : Nat} {v0 : V} {f : Nat→Join R V} (C : Fitted p k v0 f) :
    Bank R V p k v0 f where
  low n := Set.range (C.low n)
  high n := Set.range (C.high n)
  cutoff_pos := C.cutoff_pos
  order_bound := C.order_bound
  leaf_low := Submodule.subset_span C.leaf
  low_join := by
    rintro i j hi hj hp hk _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact fit_mem _ (C.low_join i j hi hj hp hk a b)
  boundary := by
    rintro i j hi hj hp hk ha hb _ ⟨t,rfl⟩ _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact C.boundary i j hi hj hp hk ha hb t a b
  later_left := by
    rintro i j hi hj hp hk hb _ ⟨t,rfl⟩ _ ⟨b,rfl⟩
    exact fit_mem _ (C.later_left i j hi hj hp hk hb t b)
  later_right := by
    rintro i j hi hj hp ha hk _ ⟨t,rfl⟩ _ ⟨a,rfl⟩
    exact fit_mem _ (C.later_right i j hi hj hp ha hk t a)

end RKResearch.Certified.RootedTreeHalfBank
