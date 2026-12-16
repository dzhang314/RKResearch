module

public import RKCert.ReviewedNative.Chronological.AnchoredGuardedScalarDegree
public import RKCert.ReviewedNative.Chronological.AnchoredScalarSampleAlignment
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

public section

/-! # At least degree plus three literal paid edges -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

private theorem retain_intervals_card (S : Finset ℕ) (live : S.Nonempty) (t : ℕ) (t₂ : 2≤t) :
    S.card+(t-2)≤(S.biUnion fun s => Finset.Icc (s+1) (s+t-1)).card := by
  classical
  let a := S.max' live
  let U := S.image (fun s => s+1)
  let V := Finset.Icc (a+2) (a+t-1)
  let R := S.biUnion fun s => Finset.Icc (s+1) (s+t-1)
  have aS : a∈S := Finset.max'_mem S live
  have sep : Disjoint U V := by
    refine Finset.disjoint_left.mpr fun j hj hk => ?_
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
    have hsMax : s≤a := S.le_max' s hs
    have hz := (Finset.mem_Icc.mp hk).1
    omega
  have lu : U⊆R := by
    intro j hj
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have lv : V⊆R := by
    intro j hj
    have ij := Finset.mem_Icc.mp hj
    exact Finset.mem_biUnion.mpr ⟨a,aS,Finset.mem_Icc.mpr ⟨by omega,ij.2⟩⟩
  have nu : U.card=S.card := Finset.card_image_of_injective _ (fun _ _ e => by omega)
  have nv : V.card=t-2 := by
    change (Finset.Icc (a+2) (a+t-1)).card=_
    rw [Nat.card_Icc]
    omega
  have ans := Finset.card_le_card (Finset.union_subset lu lv)
  rwa [Finset.card_union_of_disjoint sep,nu,nv] at ans

private theorem paid_cast_injective {K : Type*} [Field K] {m : ℕ}
    (units : ∀ k : ℕ, 0<k → k≤m → (k:K)≠0) :
    Set.InjOn (fun i : ℕ => ((i+1:ℕ):K)) {i : ℕ | i+1≤m} := by
  intro i hi j hj eq
  change i+1≤m at hi
  change j+1≤m at hj
  have eq0 : (i:K)=(j:K) := add_right_cancel (by
    simpa only [Nat.cast_add,Nat.cast_one] using eq : (i:K)+1=(j:K)+1)
  have bad (a b : ℕ) (lt : a<b) (hb : b+1≤m) (eq : (a:K)=(b:K)) : False := by
    apply units (b-a) (by omega) (by omega)
    rw [Nat.cast_sub lt.le,eq,sub_self]
  exact le_antisymm (le_of_not_gt fun h => bad j i h hi eq0.symm)
    (le_of_not_gt fun h => bad i j h hj eq0)

set_option maxHeartbeats 2800000

/-- The actual guarded first-deficient polynomial profile gives
at least `degree+3` distinct retained edges with literal genuine
states on both ends and a preceding value through the detecting
head. Both coefficients and ratios are paid. Only the global
suffix continuation and count remain downstream. -/
theorem ResidualBand.first_deficient_retained_scalar_edges
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (endUnit : ((d+1:ℕ):K)≠0)
    (sampleUnits : ∀ k : ℕ, 0<k → k≤2*(2*g*g+5*g-1) → (k:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → IsCompl G.ker H →
    let h := g*g+3*g
    let m := 2*g*g+5*g-1
    let raw (j : ℕ) : I → K := if hj : j≤d then fun k => P.powerColumn ⟨j,by omega⟩ k.val else 0
    ∃ (r : I → K[X]) (q : ℕ) (μ : K) (R : Finset ℕ),
      μ≠0 ∧ 2≤q ∧ q+3≤R.card ∧
      (∀ k, (r k).natDegree≤q) ∧ (∀ k, k.val.val < h → (r k).natDegree+2≤q) ∧
      let eval (a : ℕ) : I → K := fun k => (r k).eval (a:K)
      let ratio (a : ℕ) : K := μ*(a:K)/((a+q:ℕ):K)
      ∀ j∈R, 2≤j ∧ j<m ∧ ∃ u v w : K, u≠0 ∧ v≠0 ∧ w≠0 ∧
        ratio j≠0 ∧ ratio (j+1)≠0 ∧ v=ratio j*u ∧ w=ratio (j+1)*v ∧
        raw j=v • eval (j+1) ∧ raw (j+1)=w • eval (j+2) ∧
        ∀ k : I, k.val.val < h → raw (j-1) k=u*eval j k := by
  classical
  intro T₀ C₀ e c I D T H short split h m raw
  let W := prefixErrors P.W c
  let t := g-finrank K H
  let Q' := L.toLinearMap.comp W.mkQ
  let D' := L.toLinearMap.comp D
  let T' := L.toLinearMap.comp T
  let A := shiftedChainPencil (t := t) Q' T' D' G
  let ρ := algebraMap K[X] (RatFunc K)
  have lg : 2≤g := by omega
  have mD : m≤d := by dsimp only [m]; omega
  have mg : g+1≤m := by
    have mul : g≤g*g := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right g (by omega : 1≤g)
    dsimp only [m]
    rw [Nat.mul_assoc]
    omega
  have tl : t≤g := Nat.sub_le _ _
  have mtl : t<m := tl.trans_lt (Nat.lt_of_succ_le mg)
  have hf : 2*finrank K H≤g := (P.first_deficient_pencil_endpoint anchor tri origin top
    (fun j => units (j.val+1) (by omega) (by omega)) lg near short).2
  have t₂ : 2≤t := by dsimp only [t]; omega
  obtain ⟨r,p,μ,μ₀,clock,terminal,q₂,every,head,bezout,pen,scalar,_,rank,budget⟩ :=
    P.first_deficient_guarded_scalar_degree anchor origin units endUnit top tri large near
      G ontoG L short split
  let q := (r p).natDegree
  let cast (s : ℕ) := ((s+1:ℕ):K)
  let null (a : K) := finrank K (A.map (evalRingHom a)).mulVecLin.ker
  let S := Finset.Icc 1 (m-t)
  let Bad := S.filter fun s => 2≤null (cast s)
  let Good := S\Bad
  let R := Good.biUnion fun s => Finset.Icc (s+1) (s+t-1)
  let bad := Bad.image cast
  have badS : Bad⊆S := Finset.filter_subset _ _
  have sBound (s : ℕ) (hs : s∈S) : 0<s ∧ s+t≤m ∧ s+1≤m := by
    have hv := Finset.mem_Icc.mp hs
    omega
  have bOff : 0∉bad := by
    intro zero
    obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp zero
    exact sampleUnits _ (by omega) (by have b := (sBound s (badS hs)).2.2; omega) eq
  have bHigh : ∀ a∈bad, 2≤null a := by
    intro a ha
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hs).2
  have bCard : bad.card=Bad.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    exact paid_cast_injective (K := K) (m := m) (fun k kp kb => sampleUnits k kp (by omega))
      (sBound i (badS hi)).2.2 (sBound j (badS hj)).2.2 eq
  have gCard : Good.card=(m-t)-bad.card := by
    change (S\Bad).card=_
    rw [Finset.card_sdiff_of_subset badS,bCard,show S.card=m-t by simp [S]]
  have q₂' : 2≤q := q₂
  have bud := budget bad bOff bHigh
  have mPlus : m+1=2*g*g+5*g := by dsimp only [m]; omega
  change q+bad.card+5≤m ∧ q+bad.card+2*g+(finrank K H)*(g-1)≤2*g*g+5*g at bud
  rw [← mPlus] at bud
  have qM : q≤m := by omega
  have live : Good.Nonempty := Finset.card_pos.mp (by rw [gCard]; omega)
  have edgeCount : q+3≤R.card := by
    have c := retain_intervals_card Good live t t₂
    change Good.card+(t-2)≤R.card at c
    rw [gCard] at c
    omega
  let eval (a : ℕ) : I → K := fun k => (r k).eval (a:K)
  let ratio (a : ℕ) : K := μ*(a:K)/((a+q:ℕ):K)
  have ratioNZ (a : ℕ) (p : 0<a) (b : a≤m) : ratio a≠0 := by
    exact div_ne_zero (mul_ne_zero μ₀ (sampleUnits a p (by omega))) (sampleUnits (a+q) (by omega) (by omega))
  refine ⟨r,q,μ,R,μ₀,q₂',edgeCount,every,head,?_⟩
  intro ev rr j hj
  obtain ⟨s,hs,inside⟩ := Finset.mem_biUnion.mp hj
  have sob := sBound s (Finset.mem_sdiff.mp hs).1
  have bnd := Finset.mem_Icc.mp inside
  have jBounds : 2≤j ∧ j<m := by omega
  have sD : s+t≤d := sob.2.1.trans mD
  have simple : null (cast s)=1 := by
    have upper : ¬2≤null (cast s) := fun e => (Finset.mem_sdiff.mp hs).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1,e⟩)
    have low := P.first_deficient_sample_nullity anchor origin units top tri lg near G L.toLinearMap
      sob.1 t₂ sD short split.sup_eq_top
    change 1≤null (cast s) at low
    omega
  have paid (i : Fin t) : cast s+(i.val:K)≠0 ∧ cast s+(i.val:K)+(q:K)≠0 := by
    have val := i.isLt
    have a₀ : 0<s+1+i.val := by omega
    have am : s+1+i.val≤m := by omega
    have l := sampleUnits (s+1+i.val) a₀ (by omega)
    have r := sampleUnits (s+1+i.val+q) (by omega) (by omega)
    exact ⟨by simpa only [cast,Nat.cast_add,Nat.cast_one] using l,
      by simpa only [cast,Nat.cast_add,Nat.cast_one] using r⟩
  obtain ⟨w,wNZ,later,first,step⟩ := P.first_deficient_scalar_sample_alignment anchor origin units top
    tri lg near G L sob.1 t₂ sD short split r q μ μ₀ bezout pen scalar simple paid
  let i : Fin t := ⟨j-s,by omega⟩
  let k : Fin t := ⟨j-s-1,by omega⟩
  have now : s+i.val=j := by dsimp only [i]; omega
  have back : s+k.val=j-1 := by dsimp only [k]; omega
  have it : i.castSucc≠0 := by
    intro eq
    have same := congrArg Fin.val eq
    change j-s=0 at same
    omega
  have kt : k.succ=i.castSucc := by apply Fin.ext; change j-s-1+1=j-s; omega
  have norm (a : Fin t) :
      μ*(cast s+(a.val:K))/(cast s+(a.val:K)+(q:K))=ratio (s+a.val+1) := by
    dsimp only [cast,ratio]
    simp only [Nat.cast_add,Nat.cast_one]
    rw [add_right_comm (s:K) 1 (a.val:K)]
  refine ⟨jBounds.1,jBounds.2,w k.castSucc,w i.castSucc,w i.succ,
    wNZ _,wNZ _,wNZ _,ratioNZ j (by omega) (by omega),ratioNZ (j+1) (by omega) (by omega),?_,?_,?_,?_,?_⟩
  · have e := step k
    rw [kt,norm,back,Nat.sub_add_cancel (by omega : 1≤j)] at e
    exact e
  · have e := step i
    rwa [norm,now] at e
  · have l := later i.castSucc it
    have jd : j≤d := by omega
    change (fun k => P.powerColumn ⟨s+i.val,by have := i.isLt; omega⟩ k.val)=
      w i.castSucc • (fun k => (r k).eval (cast s+(i.val:K))) at l
    have finEq : (⟨s+i.val,by have := i.isLt; omega⟩ : Fin (d+1))=⟨j,by omega⟩ := Fin.ext now
    have actual := (congrArg (fun a : Fin (d+1) => fun k : I => P.powerColumn a k.val) finEq).symm.trans l
    change raw j=w i.castSucc • eval (j+1)
    have ea : cast s+(i.val:K)=((j+1:ℕ):K) := by
      rw [← now]; simp only [cast,Nat.cast_add,Nat.cast_one]; rw [add_right_comm (s:K) 1 (i.val:K)]
    dsimp only [raw]
    rw [dite_eq_left jd]
    rw [ea] at actual
    exact actual
  · have l := later i.succ (Fin.succ_ne_zero _)
    have jd : j+1≤d := by omega
    have idx : s+i.succ.val=j+1 := by change s+(i.val+1)=j+1; omega
    change (fun k => P.powerColumn ⟨s+i.succ.val,by have := i.isLt; omega⟩ k.val)=
      w i.succ • (fun k => (r k).eval (cast s+(i.succ.val:K))) at l
    have finEq : (⟨s+i.succ.val,by have := i.isLt; omega⟩ : Fin (d+1))=
        ⟨j+1,by omega⟩ := Fin.ext idx
    have actual := (congrArg (fun a : Fin (d+1) => fun k : I => P.powerColumn a k.val) finEq).symm.trans l
    change raw (j+1)=w i.succ • eval (j+2)
    have ea : cast s+(i.succ.val:K)=((j+2:ℕ):K) := by
      rw [← show s+i.succ.val+1=j+2 by omega]
      simp only [cast,Nat.cast_add,Nat.cast_one]
      rw [add_right_comm (s:K) 1 (i.succ.val:K)]
    dsimp only [raw]
    rw [dite_eq_left jd]
    rw [ea] at actual
    exact actual
  · intro z zh
    have pre : j-1≤d := by omega
    have ea : cast s+(k.val:K)=(j:K) := by
      rw [← Nat.sub_add_cancel (by omega : 1≤j),← back]
      simp only [cast,Nat.cast_add,Nat.cast_one]
      rw [add_right_comm (s:K) 1 (k.val:K)]
    by_cases k0 : k.castSucc=0
    · have kval : k.val=0 := congrArg Fin.val k0
      have idx : s=j-1 := by omega
      have f := first z zh
      change P.powerColumn ⟨s+0,by omega⟩ z.val=w 0*(r z).eval (cast s) at f
      change raw (j-1) z=w k.castSucc*eval j z
      rw [k0]
      dsimp only [raw]
      rw [dite_eq_left pre]
      have e0 : cast s=(j:K) := by simpa only [kval,Nat.cast_zero,add_zero] using ea
      have finEq : (⟨s+0,by omega⟩ : Fin (d+1))=⟨j-1,by omega⟩ := Fin.ext (by omega)
      rw [finEq,e0] at f
      exact f
    · have l := congrFun (later k.castSucc k0) z
      change P.powerColumn ⟨s+k.val,by have := k.isLt; omega⟩ z.val=
        w k.castSucc*(r z).eval (cast s+(k.val:K)) at l
      change raw (j-1) z=w k.castSucc*eval j z
      dsimp only [raw]
      rw [dite_eq_left pre]
      have finEq : (⟨s+k.val,by have := k.isLt; omega⟩ : Fin (d+1))=
        ⟨j-1,by omega⟩ := Fin.ext back
      rwa [finEq,ea] at l

end RKResearch.Certified.Graded.Chronological
