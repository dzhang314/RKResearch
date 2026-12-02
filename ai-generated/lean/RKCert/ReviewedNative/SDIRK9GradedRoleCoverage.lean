module

public import RKCert.ReviewedNative.SDIRK9GradedRoleProgram

@[expose] public section

/-! Exact signatures of every forward, boundary and backward bank query.
The terminal affine coordinate is retained in each matrix fit. -/
namespace RKResearch.Certified.SDIRK9Graded

def LowAt (p : Role → Prop) (n : Nat) : Prop :=
  ∀ a : Fin (loCount n),
    (∀ h : Fin 13,p (.forward n a h)) ∧
    (∀ (v : Bool) (h : Fin 13),first h=true → p (.pairMix v n a h) ∧ p (.pairSum v n a h)) ∧
    p (.smallOut n a)

def MidAt (p : Role → Prop) (i j : Nat) : Prop :=
  ∀ (a : Fin (loCount i)) (b : Fin (loCount j)),
    (i+j≤4 → ∀ h : Fin 14,p (.smallJoin i j a b h)) ∧
    (4<i+j → (∀ h : Fin 14,p (.midVec i j a b h)) ∧
      ∀ t : Fin (hiCount (i+j)),p (.midRow i j a b t))

def SourceAt (p : Role → Prop) (n : Nat) : Prop :=
  ∀ h : Fin 14,p (.dualSrc n h)

def BackAt (p : Role → Prop) (n k : Nat) : Prop :=
  ∀ (a : Fin (loCount k)) (t : Fin (hiCount (n+k))),
    (∀ h : Fin 13,p (.adjoint n k a t h)) ∧
    ∀ (left : Bool) (h : Fin 14),p (.dualJoin n k a t left h)

structure CoveredRoles (p : Role → Prop) : Prop where
  low : ∀ n, LowAt p n
  mid : ∀ i j, MidAt p i j
  source : ∀ n,5≤n → n≤9 → SourceAt p n
  back : ∀ n,5≤n → n≤9 → ∀ k,BackAt p n k

theorem CoveredRoles.imp {p q : Role→Prop} (P : CoveredRoles p) (h : ∀ g,p g→q g) :
    CoveredRoles q where
  low n a := ⟨fun i => h _ ((P.low n a).1 i),
    fun b i e => ⟨h _ (((P.low n a).2.1 b i e).1),h _ (((P.low n a).2.1 b i e).2)⟩,
    h _ (P.low n a).2.2⟩
  mid i j a b := ⟨fun e k => h _ ((P.mid i j a b).1 e k),
    fun e => ⟨fun k => h _ (((P.mid i j a b).2 e).1 k),
      fun t => h _ (((P.mid i j a b).2 e).2 t)⟩⟩
  source n hn up k := h _ (P.source n hn up k)
  back n hn up k a t := ⟨fun i => h _ ((P.back n hn up k a t).1 i),
    fun b i => h _ ((P.back n hn up k a t).2 b i)⟩

end RKResearch.Certified.SDIRK9Graded
