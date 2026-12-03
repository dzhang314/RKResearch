module

public import RKCert.ReviewedNative.GradedShiftedWordProbes
public import RKCert.ReviewedNative.GradedProducts

@[expose] public section
/-! The original rooted-tree order controls the pointwise product of
two arbitrarily shifted input words with an arbitrary common output
word.  The two input sizes add, minus their shared root. -/
namespace RKResearch.Certified.Graded.ShiftedProbes
open FiniteRootedTree ShiftedWords
open scoped FiniteRootedTree Matrix
variable {I K : Type*} [Fintype I] [Field K]

private theorem joined_order (t u : FiniteRootedTree) :
    ((t # u).order:ℕ)=(t.order:ℕ)+(u.order:ℕ)-1 := by
  have ht:=t.order.pos
  have hu:=u.order.pos
  have pos : (1:ℕ+)<t.order+u.order:=by
    change 1<((t.order+u.order:ℕ+):ℕ)
    rw [PNat.add_coe]
    omega
  simp only [order_rootedSum,PNat.sub_coe,pos,ite_true,PNat.add_coe,PNat.one_coe]

def pairTrace (l r post : List (Letter K)) : K :=
  expand (fun n=>expand (fun m=>model post (n+m-1)) r 1) l 1

theorem product_trace [CharZero K] {A : Matrix I I K} {b : I→K} {p : ℕ} (o : HasOrder p A b)
    (l r post : List (Letter K)) (pay : 1+l.length+r.length+post.length≤p) :
    reading A b post (run A l 1*run A r 1)=pairTrace l r post := by
  let R:=run A r (1:I→K)
  let L:=(reading A b post).comp (LinearMap.mulRight K R)
  have fits (t : FiniteRootedTree) (ht : (t.order:ℕ)≤1+l.length) :
      L (normTree A t)=expand (fun m=>model post ((t.order:ℕ)+m-1)) r 1:=by
    let S:=(reading A b post).comp (LinearMap.mulLeft K (normTree A t))
    have fit (u : FiniteRootedTree) (hu : (u.order:ℕ)≤1+r.length) :
        S (normTree A u)=model post ((t.order:ℕ)+(u.order:ℕ)-1):=by
      change reading A b post (normTree A t*normTree A u)=_
      rw [←normTree_rootedSum,←joined_order]
      exact reading_normTree o post (t # u) (by rw [joined_order];omega)
    have e:=probe_tree A S (fun m=>model post ((t.order:ℕ)+m-1)) (1+r.length) fit r .leaf
      (by simp only [order,PNat.one_coe];rfl)
    simpa only [normTree_leaf,order,PNat.one_coe,L,S,R,LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply] using e
  have e:=probe_tree A L (fun n=>expand (fun m=>model post (n+m-1)) r 1) (1+l.length) fits l .leaf
    (by simp only [order,PNat.one_coe];rfl)
  simpa only [normTree_leaf,order,PNat.one_coe,pairTrace,L,R,LinearMap.comp_apply,LinearMap.mulRight_apply] using e

end RKResearch.Certified.Graded.ShiftedProbes
