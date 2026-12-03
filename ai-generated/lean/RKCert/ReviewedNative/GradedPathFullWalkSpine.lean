module

public import RKCert.ReviewedNative.GradedPathTrueEndpointHeights

@[expose] public section
/-! Reading both heights on one actual full walk, not on two independently
chosen representatives at each level. -/
namespace RKResearch.Certified.GradedPathHeight
variable {I R : Type*} [Zero R] {N : Matrix I I R} {b : I→R}

private theorem read_walk {n : ℕ} {j : I} (w : Steps N b n j) :
    ∃ f : ℕ→I,f 0=j ∧ b (f n)≠0 ∧ ∀ r,r<n → N (f (r+1)) (f r)≠0 := by
  induction n generalizing j with
  | zero=>exact ⟨fun _=>j,rfl,w,fun r h=>(Nat.not_lt_zero r h).elim⟩
  | succ n ih=>
    obtain ⟨v,e,tail⟩:=w
    obtain ⟨f,h0,hb,he⟩:=ih tail
    refine ⟨fun k=>Nat.casesOn k j f,rfl,hb,?_⟩
    intro r hr
    cases r with
    | zero=>change N (f 0) j≠0; rwa [h0]
    | succ r=>exact he r (Nat.lt_of_succ_lt_succ hr)

private theorem read_prefix (f : ℕ→I) {H : ℕ} (e : ∀ k,k<H → N (f (k+1)) (f k)≠0)
    (r : ℕ) (le : r≤H) : Arrives N r (f r) := by
  induction r with
  | zero=>trivial
  | succ r ih=>exact ⟨f r,e r (by omega),ih (by omega)⟩

private theorem read_suffix (f : ℕ→I) {H : ℕ} (e : ∀ k,k<H → N (f (k+1)) (f k)≠0)
    (last : b (f H)≠0) (n r : ℕ) (eq : r+n=H) : Steps N b n (f r) := by
  induction n generalizing r with
  | zero=>exact (show b (f r)≠0 from (by simpa only [Nat.add_zero] using (show b (f (r+0))≠0 from eq ▸ last)))
  | succ n ih=>exact ⟨f (r+1),e r (by omega),ih (r+1) (by omega)⟩

structure FullSpine (N : Matrix I I R) (b : I→R) (H : ℕ) where
  node : Fin (H+1) ↪ I
  edge : ∀ t : Fin H,N (node t.succ) (node t.castSucc)≠0
  terminal : b (node (Fin.last H))≠0
  front : ∀ t,longestIncoming N H (node t)=t.val
  rear : ∀ t,longestOutgoing N b H (node t)=H-t.val

theorem full_spine {H : ℕ} (no : ∀j,¬Steps N b (H+1) j) {j : I} (w : Steps N b H j) :
    ∃ P : FullSpine N b H,P.node 0=j := by
  obtain ⟨f,h0,hb,he⟩:=read_walk w
  have both (r : Fin (H+1)) :
      longestIncoming N H (f r)=r.val ∧ longestOutgoing N b H (f r)=H-r.val := by
    have rle : r.val≤H:=Nat.le_of_lt_succ r.isLt
    have out:=read_suffix f he hb (H-r.val) r.val (by omega)
    have live : ∃ t,Steps N b t (f r):=⟨_,out⟩
    have a:=incoming_greatest no live (read_prefix f he r.val rle)
    have c:=outgoing_greatest no out
    have cap:=true_height_budget no live
    omega
  let node : Fin (H+1) ↪ I:=⟨fun i=>f i,fun i j e=>Fin.ext
    ((both i).1.symm.trans ((congrArg (longestIncoming N H) e).trans (both j).1))⟩
  exact ⟨⟨node,fun r=>he r r.isLt,hb,fun t=>(both t).1,fun t=>(both t).2⟩,h0⟩

end RKResearch.Certified.GradedPathHeight
