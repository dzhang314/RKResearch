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

/-- The first two offsets of one forbidden point can affect at
most two starts. All later offsets are handled by the actual pencil. -/
private theorem card_two_forbidden_offsets (S : Finset ℕ) (forbidden : ℕ → Prop)
    [DecidablePred forbidden] (uniq : ∀ i j, forbidden i → forbidden j → i=j) :
    (S.filter fun s => forbidden (s+1) ∨ forbidden (s+2)).card≤2 := by
  let Early := S.filter fun s => forbidden (s+1) ∨ forbidden (s+2)
  change Early.card≤2
  by_cases live : Early.Nonempty
  · obtain ⟨s,hs⟩ := live
    obtain ⟨n,hn⟩ : ∃ n, forbidden n := by
      rcases (Finset.mem_filter.mp hs).2 with f | f
      · exact ⟨s+1,f⟩
      · exact ⟨s+2,f⟩
    have sub : Early⊆({n-1,n-2} : Finset ℕ) := by
      intro a ha
      rcases (Finset.mem_filter.mp ha).2 with f | f
      · have eq := uniq (a+1) n f hn
        exact Finset.mem_insert.mpr (Or.inl (by omega))
      · have eq := uniq (a+2) n f hn
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
    exact (Finset.card_le_card sub).trans (by
      simpa only [Finset.card_singleton] using Finset.card_insert_le (n-1) ({n-2} : Finset ℕ))
  · simp [Finset.not_nonempty_iff_eq_empty.mp live]

set_option maxHeartbeats 2800000

/-- Pay the retained edges of one actual primitive scalar profile
using its whole-kernel cofactor charges. Only its detected head,
the guarded dead support, and the exact scalar relations enter. -/
theorem ResidualBand.anchored_retained_scalar_edges_of_sample_budget
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) {m : ℕ} (mD : m≤d) (mg : g+1≤m)
    {h c : ℕ} (hc : h≤c)
    (visible : ∀ w∈P.W, (∀ i : Fin (d+1), i.val<h → w i=0) → w=0)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K)) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    IsCompl G.ker H → (∀ z∈H, ∀ i : I, i.val.val<h → z i=0) →
    2*finrank K H≤g →
    ((∀ k : ℕ, 0<k → k≤2*m → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) →
    let t := g-finrank K H
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let A := shiftedChainPencil (t := t) Q' T' D' G
    let ρ := algebraMap K[X] (RatFunc K)
    ∀ (r : I → K[X]) (q : ℕ) (μ : K), μ≠0 → 2≤q →
      (∃ v : I → K[X], ∑ i, v i*r i=1) →
      (ρ ∘ r)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 →
      ρ (X+C (q:K)) • rationalRead D'.toMatrix' (ρ ∘ r)=
        RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) (ρ ∘ r)) →
      (∀ bad : Finset K, 0∉bad →
        (∀ a∈bad, 2≤finrank K (A.map (evalRingHom a)).mulVecLin.ker) →
        q+bad.card+5≤m ∧ q+bad.card+2*g+(finrank K H)*(g-1)≤m+1) →
    let raw (j : ℕ) : I → K := if hj : j≤d then fun k => P.powerColumn ⟨j,by omega⟩ k.val else 0
    ∃ R : Finset ℕ, q+3≤R.card ∧
      let eval (a : ℕ) : I → K := fun k => (r k).eval (a:K)
      let ratio (a : ℕ) : K := μ*(a:K)/((a+q:ℕ):K)
      ∀ j∈R, 2≤j ∧ j<m ∧ ∃ u v w : K, u≠0 ∧ v≠0 ∧ w≠0 ∧
        ratio j≠0 ∧ ratio (j+1)≠0 ∧ v=ratio j*u ∧ w=ratio (j+1)*v ∧
        raw j=v • eval (j+1) ∧ raw (j+1)=w • eval (j+2) ∧
        ∀ k : I, k.val.val < h → raw (j-1) k=u*eval j k := by
  classical
  intro I W D T H split support half policy t Q' D' T' A ρ r q μ μ₀ q₂ bezout pen scalar budget raw
  have tl : t≤g := Nat.sub_le _ _
  have mtl : t<m := tl.trans_lt (Nat.lt_of_succ_le mg)
  have t₂ : 2≤t := by dsimp only [t]; omega
  let cast (s : ℕ) := ((s+1:ℕ):K)
  let null (a : K) := finrank K (A.map (evalRingHom a)).mulVecLin.ker
  let S := Finset.Icc 1 (m-t)
  let Bad := S.filter fun s => 2≤null (cast s)
  let Good₀ := S\Bad
  let forbidden (n : ℕ) := n∈Finset.Icc 2 m ∧ ((n+q:ℕ):K)=0
  let Early := Good₀.filter fun s => forbidden (s+1) ∨ forbidden (s+2)
  let Good := Good₀\Early
  let R := Good.biUnion fun s => Finset.Icc (s+1) (s+t-1)
  let bad := Bad.image cast
  have badS : Bad⊆S := Finset.filter_subset _ _
  have sBound (s : ℕ) (hs : s∈S) : 0<s ∧ s+t≤m ∧ s+1≤m := by
    have hv := Finset.mem_Icc.mp hs
    omega
  have bOff : 0∉bad := by
    intro zero
    obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp zero
    exact units _ (by omega) ((sBound s (badS hs)).2.2.trans mD) eq
  have bHigh : ∀ a∈bad, 2≤null a := by
    intro a ha
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hs).2
  have bCard : bad.card=Bad.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    exact paid_cast_injective (K := K) (m := m) (fun k kp kb => units k kp (kb.trans mD))
      (sBound i (badS hi)).2.2 (sBound j (badS hj)).2.2 eq
  have gCard : Good₀.card=(m-t)-bad.card := by
    change (S\Bad).card=_
    rw [Finset.card_sdiff_of_subset badS,bCard,show S.card=m-t by simp [S]]
  have bud := budget bad bOff bHigh
  have qM : q≤m := by omega
  have uniq (i j : ℕ) (hi : forbidden i) (hj : forbidden j) : i=j := by
    obtain ⟨hi,iz⟩ := hi
    obtain ⟨hj,jz⟩ := hj
    obtain ⟨hi₂,him⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj₂,hjm⟩ := Finset.mem_Icc.mp hj
    rw [Nat.cast_add] at iz jz
    have ij : (i:K)=(j:K) := add_right_cancel (iz.trans jz.symm)
    have i₁ : 1 ≤ i := by omega
    have j₁ : 1 ≤ j := by omega
    have cast_eq : ((i-1+1:ℕ):K)=((j-1+1:ℕ):K) := by
      rw [Nat.sub_add_cancel i₁,Nat.sub_add_cancel j₁]
      exact ij
    have pair : i-1=j-1 :=
      paid_cast_injective (K := K) (m := m) (fun k kp kb => units k kp (kb.trans mD))
        (show i-1+1≤m by omega) (show j-1+1≤m by omega) cast_eq
    omega
  have earlyS : Early⊆Good₀ := Finset.filter_subset _ _
  have earlyCard : Early.card≤2 := card_two_forbidden_offsets Good₀ forbidden uniq
  have loss : Good₀.card≤Good.card+2 := by
    change Good₀.card≤(Good₀\Early).card+2
    rw [Finset.card_sdiff_of_subset earlyS]
    have cap := Finset.card_le_card earlyS
    omega
  have live : Good.Nonempty := Finset.card_pos.mp (by rw [gCard] at loss; omega)
  have edgeCount : q+3≤R.card := by
    have count := retain_intervals_card Good live t t₂
    change Good.card+(t-2)≤R.card at count
    rcases policy with every | slack
    · have empty : Early=∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨s,hs⟩
        rcases (Finset.mem_filter.mp hs).2 with f | f
        · have bound := Finset.mem_Icc.mp f.1
          exact every (s+1+q) (by omega) (by omega) f.2
        · have bound := Finset.mem_Icc.mp f.1
          exact every (s+2+q) (by omega) (by omega) f.2
      have eq : Good=Good₀ := by simp [Good,empty]
      rw [eq,gCard] at count
      omega
    · have credit : 8≤2*g+(finrank K H)*(g-1) := by
        rcases slack with large | alive
        · omega
        · have pos := Nat.mul_le_mul (show 1≤finrank K H by omega) (show 2≤g-1 by omega)
          omega
      rw [gCard] at loss
      omega
  have shifted (s n : ℕ) : cast s+(n:K)=((s+1+n:ℕ):K) := by
    simp only [cast,Nat.cast_add]
  have safe (s : ℕ) (hs : s∈Good) (n : ℕ) (hn : n∈Finset.Icc (s+1) (s+t)) :
      ((n+q:ℕ):K)≠0 := by
    intro z
    have hg₀ := (Finset.mem_sdiff.mp hs).1
    have hsS := (Finset.mem_sdiff.mp hg₀).1
    have sr := sBound s hsS
    have nb := Finset.mem_Icc.mp hn
    have f : forbidden n := ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,z⟩
    by_cases small : n=s+1 ∨ n=s+2
    · apply (Finset.mem_sdiff.mp hs).2
      refine Finset.mem_filter.mpr ⟨hg₀,?_⟩
      rcases small with eq | eq
      · exact Or.inl (eq ▸ f)
      · exact Or.inr (eq ▸ f)
    let i : Fin t := ⟨n-(s+1),by omega⟩
    have ni : s+1+i.val=n := by dsimp only [i]; omega
    have late : 2 ≤ i.val := by
      change 2 ≤ n-(s+1)
      omega
    have ordinary (j : Fin t) : cast s+(j.val:K)≠0 := by
      rw [shifted]
      exact units _ (by omega) (by have := j.isLt; omega)
    have col : cast s+(i.val:K)+(q:K)=0 := by
      rw [shifted,ni,← Nat.cast_add]
      exact z
    have high : 2≤null (cast s) := P.anchored_scalar_late_collision_bad anchor origin units top tri hc visible G L
      sr.1 t₂ (sr.2.1.trans mD) split support r q μ μ₀ bezout pen scalar ordinary i late col
    exact (Finset.mem_sdiff.mp hg₀).2 (Finset.mem_filter.mpr ⟨hsS,high⟩)
  let eval (a : ℕ) : I → K := fun k => (r k).eval (a:K)
  let ratio (a : ℕ) : K := μ*(a:K)/((a+q:ℕ):K)
  have ratioNZ (a : ℕ) (p : 0<a) (b : a≤m) (den : ((a+q:ℕ):K)≠0) : ratio a≠0 :=
    div_ne_zero (mul_ne_zero μ₀ (units a p (b.trans mD))) den
  refine ⟨R,edgeCount,?_⟩
  intro ev rr j hj
  obtain ⟨s,hs,inside⟩ := Finset.mem_biUnion.mp hj
  have hg₀ := (Finset.mem_sdiff.mp hs).1
  have sob := sBound s (Finset.mem_sdiff.mp hg₀).1
  have bnd := Finset.mem_Icc.mp inside
  have jBounds : 2≤j ∧ j<m := by omega
  have sD : s+t≤d := sob.2.1.trans mD
  have simple : null (cast s)=1 := by
    have upper : ¬2≤null (cast s) := fun e => (Finset.mem_sdiff.mp hg₀).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hg₀).1,e⟩)
    have low := P.actual_chain_sample_nullity anchor origin units top tri hc visible G L.toLinearMap
      sob.1 t₂ sD split.sup_eq_top support
    change 1≤null (cast s) at low
    omega
  have paid (i : Fin t) : cast s+(i.val:K)≠0 ∧ cast s+(i.val:K)+(q:K)≠0 := by
    have val := i.isLt
    have a₀ : 0<s+1+i.val := by omega
    have am : s+1+i.val≤m := by omega
    have l := units (s+1+i.val) a₀ (am.trans mD)
    have r := safe s hs (s+1+i.val) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    exact ⟨by simpa only [cast,Nat.cast_add,Nat.cast_one] using l,
      by simpa only [cast,Nat.cast_add,Nat.cast_one] using r⟩
  obtain ⟨w,wNZ,later,first,step⟩ := P.anchored_scalar_sample_alignment anchor origin units top
    tri hc visible G L sob.1 t₂ sD split support r q μ μ₀ bezout pen scalar simple paid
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
    wNZ _,wNZ _,wNZ _,ratioNZ j (by omega) (by omega)
      (safe s hs j (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)),
    ratioNZ (j+1) (by omega) (by omega)
      (safe s hs (j+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)),?_,?_,?_,?_,?_⟩
  · have e := step k
    rw [kt,norm,back,Nat.sub_add_cancel (show 1 ≤ j by omega)] at e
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
      rw [← Nat.sub_add_cancel (show 1 ≤ j by omega),← back]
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


/-- The historical exact first-deficient sample range is a specialization
of the retained-edge argument with an explicit sample cutoff. -/
theorem ResidualBand.anchored_retained_scalar_edges_of_profile
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    {h c : ℕ} (hc : h≤c)
    (visible : ∀ w∈P.W, (∀ i : Fin (d+1), i.val<h → w i=0) → w=0)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K)) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    IsCompl G.ker H → (∀ z∈H, ∀ i : I, i.val.val<h → z i=0) →
    2*finrank K H≤g →
    ((∀ k : ℕ, 0<k → k≤2*(2*g*g+5*g-1) → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) →
    let t := g-finrank K H
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let A := shiftedChainPencil (t := t) Q' T' D' G
    let ρ := algebraMap K[X] (RatFunc K)
    let m := 2*g*g+5*g-1
    ∀ (r : I → K[X]) (q : ℕ) (μ : K), μ≠0 → 2≤q →
      (∃ v : I → K[X], ∑ i, v i*r i=1) →
      (ρ ∘ r)∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 →
      ρ (X+C (q:K)) • rationalRead D'.toMatrix' (ρ ∘ r)=
        RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) (ρ ∘ r)) →
      (∀ bad : Finset K, 0∉bad →
        (∀ a∈bad, 2≤finrank K (A.map (evalRingHom a)).mulVecLin.ker) →
        q+bad.card+5≤m ∧ q+bad.card+2*g+(finrank K H)*(g-1)≤m+1) →
    let raw (j : ℕ) : I → K := if hj : j≤d then fun k => P.powerColumn ⟨j,by omega⟩ k.val else 0
    ∃ R : Finset ℕ, q+3≤R.card ∧
      let eval (a : ℕ) : I → K := fun k => (r k).eval (a:K)
      let ratio (a : ℕ) : K := μ*(a:K)/((a+q:ℕ):K)
      ∀ j∈R, 2≤j ∧ j<m ∧ ∃ u v w : K, u≠0 ∧ v≠0 ∧ w≠0 ∧
        ratio j≠0 ∧ ratio (j+1)≠0 ∧ v=ratio j*u ∧ w=ratio (j+1)*v ∧
        raw j=v • eval (j+1) ∧ raw (j+1)=w • eval (j+2) ∧
        ∀ k : I, k.val.val < h → raw (j-1) k=u*eval j k := by
  have mD : 2*g*g+5*g-1≤d := by omega
  have mg : g+1≤2*g*g+5*g-1 := by
    have mul : g≤g*g := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right g (by omega : 1≤g)
    rw [Nat.mul_assoc]
    omega
  exact P.anchored_retained_scalar_edges_of_sample_budget anchor origin units top tri
    large mD mg hc visible G L

/-- The actual guarded first-deficient polynomial profile gives
at least `degree+3` distinct retained edges with literal genuine
states on both ends and a preceding value through the detecting
head. Both coefficients and ratios are paid. Only the global
suffix continuation and count remain downstream. Later collisions
are already in the bad-start budget, so at most two additional
starts are removed. -/
theorem ResidualBand.first_deficient_retained_scalar_edges_of_collision_guard
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (endUnit : ((d+1:ℕ):K)≠0)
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
    ((∀ k : ℕ, 0<k → k≤2*(2*g*g+5*g-1) → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) →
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
  intro T₀ C₀ e c I D T H short split policy h m raw
  have lg : 2≤g := by omega
  have hc : h≤c := by dsimp only [h,c]; omega
  obtain ⟨visible,support⟩ := P.first_deficient_sample_geometry origin top tri lg near short
  have half : 2*finrank K H≤g := (P.first_deficient_pencil_endpoint anchor tri origin top
    (fun j => units (j.val+1) (by omega) (by omega)) lg near short).2
  obtain ⟨r,p,μ,μ₀,clock,terminal,q₂,every,head,bezout,pen,scalar,_,rank,budget⟩ :=
    P.first_deficient_guarded_scalar_degree anchor origin units endUnit top tri large near
      G ontoG L short split
  let q := (r p).natDegree
  have charge (bad : Finset K) (off : 0∉bad) (high : ∀ a∈bad,
      2≤finrank K ((shiftedChainPencil (t := g-finrank K H)
        (L.toLinearMap.comp (prefixErrors P.W c).mkQ) (L.toLinearMap.comp T)
        (L.toLinearMap.comp D) G).map (evalRingHom a)).mulVecLin.ker) :
      q+bad.card+5≤m ∧ q+bad.card+2*g+(finrank K H)*(g-1)≤m+1 := by
    obtain ⟨lo,hi⟩ := budget bad off high
    have mPlus : m+1=2*g*g+5*g := by dsimp only [m]; omega
    exact ⟨lo,hi.trans_eq mPlus.symm⟩
  obtain ⟨R,count,edges⟩ := P.anchored_retained_scalar_edges_of_profile anchor origin units top tri
    large near hc visible G L split support half policy r q μ μ₀ q₂ bezout pen scalar charge
  exact ⟨r,q,μ,R,μ₀,q₂,count,every,head,edges⟩

/-- The original doubled-range guard gives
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
  intro T₀ C₀ e c I D T H short split
  exact P.first_deficient_retained_scalar_edges_of_collision_guard anchor origin units endUnit top tri large near G ontoG L short split (Or.inl sampleUnits)

end RKResearch.Certified.Graded.Chronological
