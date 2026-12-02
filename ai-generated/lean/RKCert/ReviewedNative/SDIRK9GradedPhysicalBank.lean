module

public import RKCert.ReviewedNative.SDIRK9GradedPhysicalActions
public import RKCert.ReviewedNative.QuadraticPairHalfBankOrder
import Mathlib.Tactic.Ring

@[expose] public section

/-! End-to-end structural transfer. Besides the actual dense graded
identities, it uses only the literal seed and the two roots of each
archived stage factor. In particular this is not an ansatz on the ranks
or images of arbitrary trees. -/
namespace RKResearch.Certified.SDIRK9Graded

open SDIRK9ThirteenPhysicalLayout QuadraticPairStage AffineLastMatrix RootedTreeHalfBank
open scoped Matrix BigOperators
variable {F : Type*} [Field F] {D : Symbols} {f : Nat→F}

def realJoin (D : Symbols) (f : Nat→F) (n : Nat) : Join F (Axis→F) :=
  changeJoin stateEquiv (joined (pairPValue D f) (pairSValue D f) (siteStage D f) n)

theorem operand_tail (D : Symbols) (f : Nat→F) (v : Bool) (n : Nat) (a : Fin (loCount n)) :
    f (D.operand v n a 13)=(stateEquiv.symm (lowVec D f n a)).2 := by
  change f (D.operand v n a 13)=f (D.low n a 13)
  simp [Symbols.operand]

theorem Paid.coordinates (P : Paid D f)
    (hs : stateEquiv (seed (S:=Fin 3) (D:=Fin 5))=lowVec D f 1 ⟨0,by decide⟩) :
    Coordinates D f (stateEquiv seed) (realJoin D f) where
  seed := hs
  knownRight := by
    intro j b x
    rw [P.times_action true j b x,P.operand_acted j b,operand_tail D f true j b]
    apply congrArg stateEquiv
    exact Prod.ext (times_comm _ _ _ _) (mul_comm _ _)
  knownLeft := by
    intro i a j y
    rw [P.times_action false i a,operand_unacted D f i a,operand_tail D f false i a,grade_action D f j y,stateEquiv.symm_apply_apply]
    rfl

theorem terminal_value (D : Symbols) (f : Nat→F) (n : Nat) (x : Axis→F) :
    rowMap (terminal D f n) x=(modelOut (siteOutput D f) n) (stateEquiv.symm x) := by
  have total : (∑ i : Fin 13,f (D.w i)*x i.castSucc)=siteOutput D f ⬝ᵥ (stateEquiv.symm x).1 := by
    have e := Equiv.sum_comp physicalOrder (fun s => siteOutput D f s*(stateEquiv.symm x).1 s)
    change (∑ i : Fin 13,f (D.w (physicalOrder.symm (physicalOrder i)))*
        x ((physicalOrder.symm (physicalOrder i)).castSucc))=_ at e
    unfold dotProduct
    simpa only [physicalOrder.symm_apply_apply] using e
  change (∑ h,terminal D f n h*x h)=(n:F)*(siteOutput D f ⬝ᵥ (stateEquiv.symm x).1)-x (Fin.last 13)
  rw [Fin.sum_univ_castSucc,← total,Finset.mul_sum]
  have eq : (∑ i : Fin 13,terminal D f n i.castSucc*x i.castSucc)=
      ∑ i : Fin 13,(n:F)*(f (D.w i)*x i.castSucc) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [terminal,Fin.val_castSucc,i.isLt,ite_true,mul_assoc]
  rw [eq]
  simp [terminal,sub_eq_add_neg]

theorem Paid.actual_order (P : Paid D f)
    (seedOK : stateEquiv (seed (S:=Fin 3) (D:=Fin 5))=lowVec D f 1 ⟨0,by decide⟩)
    (u v : Fin 5→F) (hu : ∀ i,u i≠v i) (hp : ∀ i,u i*v i=pairPValue D f i)
    (hs : ∀ i,u i+v i=pairSValue D f i) (g : F) (N : Matrix Site Site F)
    (Aeq : g • (1 : Matrix Site Site F)+N=siteStage D f) :
    HasOrder 9 (literalA u v g N) (literalB u v (siteOutput D f)) := by
  apply (literal_order u v g N _ 9).2
  let P0 := physical u v (pairPValue D f) (pairSValue D f) hu hp hs g N
  let G := P0.coordinates stateEquiv
  have coords : Coordinates D f (stateEquiv seed)
      (fun n => changeJoin stateEquiv (joined (pairPValue D f) (pairSValue D f) (g • (1 : Matrix Site Site F)+N) n)) := by
    rw [Aeq]
    exact P.coordinates seedOK
  let B := (P.fitted coords).bank
  have out (n : Nat) : G.residual (siteOutput D f ᵥ* interpolation u v) n=rowMap (terminal D f n) := by
    apply LinearMap.ext
    intro x
    change P0.residual (siteOutput D f ᵥ* interpolation u v) n (stateEquiv.symm x)=_
    rw [show P0.residual (siteOutput D f ᵥ* interpolation u v) n=modelOut (siteOutput D f) n from
      physical_row u v _ _ hu hp hs g N _ n]
    exact (terminal_value D f n x).symm
  apply G.hasOrder B
  · rintro n _ _ _ _ ⟨a,rfl⟩
    rw [out]
    exact P.terminal_low n a
  · intro n hn hp'
    rw [out]
    exact fit_mem _ (P.terminal_high n hn hp')

end RKResearch.Certified.SDIRK9Graded
