module

public import RKCert.ReviewedNative.DIRK11RealPhysicalGhosts
public import Mathlib.Data.Fin.Rev

@[expose] public section

/-! Native real physical assembly. Construct the finite matrix,
transport its eight literal reverse reads, and apply exact order
eleven plus the nonzero order-twelve bush. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

open RKResearch RKResearch.FiniteRootedTree
open RealInterval.IntegerTrace Polynomial
open Jacobi Jacobi.Reverse13
open scoped Polynomial Matrix BigOperators FiniteRootedTree

structure Deck where
  X : Contact.Inputs
  n : OrdinaryNodes X
  d : Contact.Sweep.Domain X
  live : MassLive n
  aRoot : (RootPrefix.QZ X.z).eval X.a=0
  pRoot : (RootPrefix.PZA X.z X.a).eval X.p=0
  rRoot : (RootPrefix.FZAP X.z X.a X.p).eval X.r=0
  mark : Contact.value X=0

namespace Deck
variable (D : Deck)

noncomputable abbrev W := weightedChart D.n D.d D.live
noncomputable abbrev G := ghostChart D.n D.d D.live D.pRoot D.rRoot D.mark
noncomputable abbrev Sg := massGeometry D.n D.d D.live
noncomputable def N : Matrix Stage Stage ℝ := closeGhostColumns D.G.filled (xs D.n)
noncomputable def A : Matrix Stage Stage ℝ := physicalAction D.X.z D.N
noncomputable abbrev H := hmass D.n D.d D.live
noncomputable abbrev γ := leg D.X

theorem zlive : D.X.z≠0 := (zpos D.X D.d).ne'

theorem leg_cancel : D.X.z*legX D.X=D.γ := by
  rw [legX,mul_comm,div_mul_cancel₀ _ D.zlive]

theorem lower : D.N.IsLowerTriangular := by
  apply close_lower
  intro i j h
  change base D.n D.d D.live i j+D.G.correction i j=0
  rw [base_lower D.n D.d D.live h,D.G.correction_lower i j h,zero_add]

theorem pure_quad (Q : ℝ[X]) (Qcap : Q.natDegree≤10) :
    quad (w D.n) (ts D.n) Q=integral01 Q := by
  obtain ⟨J,mon,deg,roots,s,eq⟩ := D.n.pure_nodal D.d D.aRoot
  apply eleven_quadratures (w D.n) (ts D.n) D.X.z s J mon deg eq
  · intro i
    by_cases h : i∈Set.range pure7
    · obtain ⟨j,rfl⟩ := h
      apply Or.inr
      have h : ts D.n (pure7 j)=D.n.pureClock j := congrFun (pure_alignment D.n D.d) j
      rw [h]
      exact roots j
    · exact Or.inl (w_off D.n _ h)
  · exact pure_low D.n D.d
  · exact Qcap

theorem ghost_quad (Q : ℝ[X]) (Qcap : Q.natDegree≤7) :
    quad (masses D.n) (ts D.n) Q=0 := by
  have T := tied_scalar D.n D.d D.mark D.live
  exact eight_ghost_moments (w D.n) (masses D.n) (ts D.n) (stageA D.X) ξ υ
    (Γphys D.X).leadingCoeff (εphys D.X) (Γphys D.X) (δphys D.X)
    T.gammaLive T.δdegree T.δderDegree T.δzero radau_sum radau_prod T.Γdegree
    D.pure_quad T.locations T.coupled T.small Q Qcap

theorem ratio : D.H 9=earlyRho ξ υ*D.H 10 := by
  have T := tied_scalar D.n D.d D.mark D.live
  exact barycentric_radau_ratio D.Sg (stageA D.X) ξ υ (εphys D.X) (Γphys D.X) (δphys D.X)
    T.aLive T.Γdegree.1.le T.δdegree T.δderDegree T.δzero radau_sum radau_prod
    (radau_clock D.X D.d ξ) (radau_clock D.X D.d υ) T.gapX T.gapY D.pure_quad D.ghost_quad
    T.locations T.coupled origin_ne_ghost (w_ghost D.n) T.old T.Γx

theorem dirtyY : β D.n D.d D.live*D.H 10=legX D.X*earlyYDirt υ := by
  have hy : D.H 10≠0 := (D.Sg.barycentric_unit 4).ne_zero
  unfold β
  exact div_mul_cancel₀ _ hy

theorem dirtyX : β D.n D.d D.live*D.H 9=legX D.X*(earlyRho ξ υ*earlyYDirt υ) := by
  rw [D.ratio]
  calc
    _ = earlyRho ξ υ*(β D.n D.d D.live*D.H 10) := by ring
    _ = _ := by rw [D.dirtyY]; ring

theorem weighted (k : ℕ) (hk : k≤4) :
    ∃ F : ℝ[X], (k<2→F=0) ∧ F.natDegree≤k-2 ∧
      ∀ i, mat D.N (w D.n*(xs D.n)^k) i=D.W.moment i k+masses D.n i*F.eval (xs D.n i) := by
  obtain ⟨F,F0,Fd,e⟩ := D.W.skeleton_spec k hk
  refine ⟨F,F0,Fd,?_⟩
  intro i
  rw [←power_vec,mat_dot,N,close_weighted _ _ _ (w_ghost D.n)]
  have g := D.G.filled_weighted (w D.n) (fun j => by
    obtain ⟨r,hr⟩ := old_ghost (by decide : 3≤3) j
    rw [←hr]; exact w_ghost D.n r) k i
  change dot (D.G.filled i) (power (w D.n) (xs D.n) k)=
    D.W.moment i k+masses D.n i*F.eval (xs D.n i)
  change dot (D.G.filled i) (power (w D.n) (xs D.n) k)=
    dot (base D.n D.d D.live i) (power (w D.n) (xs D.n) k) at g
  rw [g]
  rw [base_weighted,power_vec,←mat_dot]
  exact e i

private theorem Ccap (x : Contact.Inputs) : (Csource x).natDegree≤2 := by
  unfold Csource
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)

private theorem Bcap (x : Contact.Inputs) : (B x).natDegree≤1 := by
  unfold B
  exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

private theorem Tcap (x : Contact.Inputs) (k : Fin 3) : (vSource x k).natDegree≤k.val+1 := by
  fin_cases k
  · exact Bcap x
  · change (Polynomial.X*B x-Csource x).natDegree≤2
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by rw [natDegree_X]; have := Bcap x; omega)) (Ccap x)
  · change (Lambda x).natDegree≤3
    unfold Lambda
    rw [smul_eq_C_mul]
    exact (natDegree_sub_le _ _).trans (max_le (cubic_cap _ _ _ _)
      ((natDegree_C_mul_le _ _).trans (cubic_cap _ _ _ _)))

theorem V (k : ℕ) (hk : k≤2) :
    ∃ T : ℝ[X], ∃ ν : ℝ, T.natDegree≤k+1 ∧ (k<2→ν=0) ∧
      ∀ i, i≠12 → mat D.N ((masses D.n-w D.n*nodal (xs D.n) (P D.X))*(xs D.n)^k) i =
        masses D.n i*T.eval (xs D.n i)-w D.n i*(primitive (P D.X*Polynomial.X^k)).eval (xs D.n i)+
          ν*w D.n i*(hclock D.X.z).eval (xs D.n i) := by
  let j : Fin 3 := ⟨k,by omega⟩
  refine ⟨vSource D.X j,vν D.X j,Tcap D.X j,?_,?_⟩
  · intro h
    have nj : j≠2 := fun e => by
      have e' : k=2 := congrArg Fin.val e
      omega
    simp [vν,nj]
  · intro i ni
    have e := D.G.final_V i ni j
    change dot (D.N i) (power (Vvec D.n) (xs D.n) k)=vTarget D.n i j at e
    rw [power_vec,←mat_dot] at e
    exact e

private theorem notOld (j : Stage) (h : j.val<5 ∨ 7<j.val) :
    j∉Set.range (old 3 (by decide)) := by
  rintro ⟨q,rfl⟩
  simp only [old_val] at h
  have := q.isLt
  omega

theorem entry_off_old (i j : Stage) (hc : i≠12 ∨ j∉Set.range ghosts)
    (hg : j.val<5 ∨ 7<j.val) :
    D.N i j=D.W.skeleton i j+fixed D.n D.d D.live i j := by
  rw [N,close_off _ _ _ _ hc]
  change base D.n D.d D.live i j+D.G.correction i j=_
  rw [D.G.correction_off i j (notOld j hg),add_zero]
  rfl

private theorem no_ghost (j : Stage) (h : j.val<5 ∨ j=8 ∨ 10<j.val) : j∉Set.range ghosts := by
  rintro ⟨k,rfl⟩
  have hv := ghosts_val k
  have k5 := k.isLt
  rcases h with l|e|u
  · rw [hv] at l; split at l <;> omega
  · have v := congrArg Fin.val e
    rw [hv] at v
    change (if k.val<3 then k.val+5 else k.val+6)=8 at v
    split at v <;> omega
  · rw [hv] at u; split at u <;> omega

theorem colA (i : Stage) : D.N i 8=aTap D.X i := by
  have ng := no_ghost 8 (Or.inr (Or.inl rfl))
  rw [D.entry_off_old _ _ (Or.inr ng) (Or.inr (by decide)),D.W.skeleton_at_a,
    fixed_off _ _ _ _ _ (by decide) ng,add_zero]
  rfl

theorem colO (i : Stage) : D.N i 12=0 := by
  have ng := no_ghost 12 (Or.inr (Or.inr (by decide)))
  rw [D.entry_off_old _ _ (Or.inr ng) (Or.inr (by decide)),
    D.W.skeleton_off _ _ (by decide) (by decide) (by decide),fixed_off _ _ _ _ _ (by decide) ng,zero_add]

theorem colD (i : Stage) : D.N i 11=(unit 11 (legX D.X/2)+unit 12 (legX D.X/2)) i := by
  have ng := no_ghost 11 (Or.inr (Or.inr (by decide)))
  rw [D.entry_off_old _ _ (Or.inr ng) (Or.inr (by decide)),D.W.skeleton_off _ _ (by decide) (by decide) (by decide),
    zero_add]
  have z : D.H 11=0 := hmass_off D.n D.d D.live _ ng
  unfold fixed
  fin_cases i <;> simp [unit,z,smul_eq_mul]

noncomputable def rowX : Vec :=
  unit 9 (legX D.X*(1-ξ))+unit 10 (legX D.X*earlyXY ξ υ)+
    unit 11 (legX D.X*(earlyRho ξ υ*earlyYDirt υ))
noncomputable def rowY : Vec :=
  unit 10 (legX D.X*earlyYSelf υ)+unit 11 (legX D.X*earlyYDirt υ)

theorem colX (i : Stage) (h : i≠12) : D.N i 9=D.rowX i := by
  rw [D.entry_off_old _ _ (Or.inl h) (Or.inr (by decide)),
    D.W.skeleton_off _ _ (by decide) (by decide) (by decide),zero_add]
  have b : β D.n D.d D.live*hmass D.n D.d D.live 9=legX D.X*(earlyRho ξ υ*earlyYDirt υ) := D.dirtyX
  unfold fixed rowX
  fin_cases i <;> simp [unit,smul_eq_mul,b] at h ⊢

theorem colY (i : Stage) (h : i≠12) : D.N i 10=D.rowY i := by
  rw [D.entry_off_old _ _ (Or.inl h) (Or.inr (by decide)),
    D.W.skeleton_off _ _ (by decide) (by decide) (by decide),zero_add]
  have b : β D.n D.d D.live*hmass D.n D.d D.live 10=legX D.X*earlyYDirt υ := D.dirtyY
  unfold fixed rowY
  fin_cases i <;> simp [unit,smul_eq_mul,b] at h ⊢

theorem rowD : D.N 11=β D.n D.d D.live • D.H+unit 11 (legX D.X/2) := by
  have e : closeGhostColumns D.G.filled (xs D.n) 11=D.G.filled 11 :=
    funext (fun j => close_off _ _ _ _ (Or.inl (by decide)))
  rw [N,e,GhostChart.filled]
  change base D.n D.d D.live 11+D.G.correction 11=_
  have z : D.G.correction 11=0 := by norm_num [GhostChart.correction]
  rw [z,add_zero,base,skeleton_dirty_zero D.n D.d D.live]
  simp [fixed]

theorem phys_read (v : Vec) (j : Stage) :
    mat D.A v j=D.X.z*dot (fun i => D.N i j) v := by
  simp only [A,physicalAction,mat,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,dot,Matrix.transpose_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem ghost_col (j : Fin 5) :
    (∑ i, D.N i (ghosts j))=oClock D.X-xs D.n (ghosts j) :=
  close_sum _ _ _ ⟨j,rfl⟩

theorem no_origin (j : Stage) : D.A 12 j=0 := by
  change D.X.z*D.N j 12=0
  rw [D.colO,mul_zero]

theorem late_clock (j : Fin 5) : nodes D.A (ghosts j)=1-ts D.n (ghosts j) := by
  change mat D.A (1:Vec) (ghosts j)=_
  rw [D.phys_read,dot]
  simp only [Pi.one_apply,mul_one]
  rw [D.ghost_col]
  change D.X.z*(oClock D.X-xs D.n (ghosts j))=1-D.X.z*xs D.n (ghosts j)
  rw [mul_sub,show D.X.z*oClock D.X=1 from origin_one D.n D.d]

private theorem close_decomp (j : Fin 5) (R : Vec) (r : ∀ i≠12, D.N i (ghosts j)=R i)
    (off : R 12=0) :
    (fun i => D.N i (ghosts j))=R+unit 12 (oClock D.X-xs D.n (ghosts j)-dot R 1) := by
  have e : (fun i => D.N i (ghosts j))=R+unit 12 (D.N 12 (ghosts j)) := by
    funext i
    by_cases h : i=12
    · subst i; simp [unit,off]
    · simp [unit,h,r i h]
  have ex := congrArg (fun v : Vec => dot v 1) e
  rw [dot_add,dot_unit] at ex
  change (∑ i, D.N i (ghosts j)*(1:Vec) i)=_ at ex
  simp only [Pi.one_apply,mul_one] at ex
  rw [D.ghost_col] at ex
  have ee : D.N 12 (ghosts j)=oClock D.X-xs D.n (ghosts j)-dot R 1 := by linarith only [ex]
  rwa [ee] at e

theorem pure_row (v : Vec) :
    mat D.A v 8=D.γ*(radauTap ξ υ*v 9+radauTap υ ξ*v 10+(1/9)*v 12) := by
  have c : (fun i => D.N i 8)=unit 9 (legX D.X*radauTap ξ υ)+
      unit 10 (legX D.X*radauTap υ ξ)+unit 12 (legX D.X/9) := by
    funext i
    rw [D.colA]
    unfold aTap
    split_ifs <;> simp_all [unit]
  rw [D.phys_read,c,dot_add,dot_add,dot_unit,dot_unit,dot_unit]
  have h := D.leg_cancel
  linear_combination
    (radauTap ξ υ*v 9+radauTap υ ξ*v 10+(1/9)*v 12)*h

theorem dirty_row (v : Vec) :
    mat D.A v 11=(D.γ/2)*(v 12+v 11) := by
  rw [D.phys_read,show (fun i => D.N i 11)=_ from funext D.colD,dot_add,dot_unit,dot_unit]
  linear_combination ((v 12+v 11)/2)*D.leg_cancel

theorem dirtyColumn :
    ∃ α β' : ℝ, mat D.A D.Sg.dirtyColumn=α • D.Sg.dirtyColumn+β' • D.H := by
  refine ⟨D.γ/2,D.X.z*β D.n D.d D.live,?_⟩
  ext i
  rw [D.phys_read]
  have h : D.Sg.dirtyColumn=unit 11 1 := by
    have e : D.Sg.dirty=11 := rfl
    ext j
    simp [SupportGeometry.dirtyColumn,e,unit]
  rw [h]
  have dotC : dot (fun j => D.N j i) (unit 11 1)=D.N 11 i := by
    unfold dot
    rw [Finset.sum_eq_single (11:Stage)]
    · simp [unit]
    · intro j _ ne; simp [unit,ne]
    · simp
  rw [dotC,show D.N 11 i=(β D.n D.d D.live • D.H+unit 11 (legX D.X/2)) i from congrFun D.rowD i]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases e : i=11
  · simp only [unit,e,ite_true]
    linear_combination D.leg_cancel/2
  · simp [unit,e]
    ring

private theorem origin_clock_diff (j : Stage) :
    D.X.z*(oClock D.X-xs D.n j)=1-ts D.n j := by
  change D.X.z*(oClock D.X-xs D.n j)=1-D.X.z*xs D.n j
  rw [mul_sub,show D.X.z*oClock D.X=1 from origin_one D.n D.d]

theorem earlyX (v : Vec) :
    mat D.A v 9=D.γ*(earlyRho ξ υ*earlyYDirt υ*v 11+
      earlyXY ξ υ*v 10+(1-ξ)*v 9+(ξ-earlyRho ξ υ*earlyYDirt υ-earlyXY ξ υ-(1-ξ))*v 12) := by
  have e : (fun i => D.N i 9)=D.rowX+
      unit 12 (oClock D.X-xs D.n 9-dot D.rowX 1) :=
    D.close_decomp 3 D.rowX D.colX (by norm_num [rowX,unit])
  have t9 : ts D.n 9=1-D.γ*ξ := radau_clock D.X D.d ξ
  have q := D.origin_clock_diff 9
  rw [t9] at q
  rw [D.phys_read,e,dot_add,dot_unit]
  unfold rowX
  simp only [dot_add,dot_unit,Pi.one_apply,mul_one]
  linear_combination v 12*q+
    ((1-ξ)*v 9+earlyXY ξ υ*v 10+(earlyRho ξ υ*earlyYDirt υ)*v 11-
      ((1-ξ)+earlyXY ξ υ+earlyRho ξ υ*earlyYDirt υ)*v 12)*D.leg_cancel

theorem earlyY (v : Vec) :
    mat D.A v 10=D.γ*(earlyYDirt υ*v 11+earlyYSelf υ*v 10+(υ-earlyYDirt υ-earlyYSelf υ)*v 12) := by
  have e : (fun i => D.N i 10)=D.rowY+
      unit 12 (oClock D.X-xs D.n 10-dot D.rowY 1) :=
    D.close_decomp 4 D.rowY D.colY (by norm_num [rowY,unit])
  have t10 : ts D.n 10=1-D.γ*υ := radau_clock D.X D.d υ
  have q := D.origin_clock_diff 10
  rw [t10] at q
  rw [D.phys_read,e,dot_add,dot_unit]
  unfold rowY
  simp only [dot_add,dot_unit,Pi.one_apply,mul_one]
  linear_combination v 12*q+
    (earlyYSelf υ*v 10+earlyYDirt υ*v 11-(earlyYSelf υ+earlyYDirt υ)*v 12)*D.leg_cancel

theorem tied_source :
    TiedSource D.A (w D.n) (masses D.n) (ts D.n) 12 D.Sg 5 (rebase D.X.z (P D.X))
      (stageA D.X) ξ υ := by
  refine ⟨origin_one D.n D.d,D.no_origin,origin_ne_ghost,w_ghost D.n,?_,?_,
    radau_sum,radau_prod,rfl,rfl,radau_clock D.X D.d ξ,radau_clock D.X D.d υ,
    D.pure_row,(by change (12:Stage)≠11; decide),w_dirty D.n,D.dirtyColumn,D.dirty_row,D.earlyX,D.earlyY,fun j _ _ => D.late_clock j⟩
  · intro k hk
    obtain ⟨F,F0,Fd,e⟩ := D.weighted k hk
    exact physical_weighted D.X.z D.zlive D.N (w D.n) (masses D.n) (xs D.n) k F Fd F0 e
  · intro k hk
    obtain ⟨T,ν,Td,ν0,e⟩ := D.V k hk
    exact physical_V D.X.z D.zlive D.N (w D.n) (masses D.n) (xs D.n) 12 (P D.X) T k ν Td ν0 e

theorem exact_unrelabelled : HasOrder 11 D.A (w D.n) ∧ ¬HasOrder 12 D.A (w D.n) := by
  obtain ⟨J,mon,deg,roots,s,eq⟩ := D.n.pure_nodal D.d D.aRoot
  obtain ⟨zl,zh⟩ := z_actual_bounds D.X D.d
  obtain ⟨_,_,j4,_,j5⟩ := Jacobi.interval_guards zl zh
  have n5 : (J5:ℝ[X]).eval D.X.z≠0 := fun e => by rw [e,zero_div] at j5; exact (lt_irrefl _ j5)
  refine D.tied_source.exact_order ((rebase_cap _ _).trans (P_cap _)) D.X.z s J mon deg eq
    j4.ne' n5 ?_ (pure_low D.n D.d) (Γphys D.X).leadingCoeff (εphys D.X) (Γphys D.X) (δphys D.X)
    (tied_scalar D.n D.d D.mark D.live)
  intro i
  by_cases h : i∈Set.range pure7
  · obtain ⟨j,rfl⟩ := h
    apply Or.inr
    have h : ts D.n (pure7 j)=D.n.pureClock j := congrFun (pure_alignment D.n D.d) j
    rw [h]
    exact roots j
  · exact Or.inl (w_off D.n _ h)

end Deck

private theorem relabelPhi (e : Equiv.Perm Stage) (A : Matrix Stage Stage ℝ) (t : FiniteRootedTree) :
    Φ t A ∘ e = Φ t (A.submatrix e e) := by
  have interact (v : Vec) : (A *ᵥ v) ∘ e=(A.submatrix e e) *ᵥ (v∘e) := by
    ext i
    change (∑ j, A (e i) j*v j)=∑ j, A (e i) (e j)*v (e j)
    exact (Equiv.sum_comp e (fun j => A (e i) j*v j)).symm
  induction t with
  | leaf => rfl
  | butcherProduct u v hu hv =>
    change (Φ u A ∘ e)*((A *ᵥ Φ v A)∘e)=_
    rw [hu,interact,hv]
    rfl

theorem relabel_order_iff (e : Equiv.Perm Stage) (A : Matrix Stage Stage ℝ) (b : Vec) (k : ℕ) :
    HasOrder k (A.submatrix e e) (b∘e) ↔ HasOrder k A b := by
  have q (t : FiniteRootedTree) : (b∘e)⬝ᵥ Φ t (A.submatrix e e)=b⬝ᵥ Φ t A := by
    rw [←relabelPhi e A]
    exact Equiv.sum_comp e (fun j => b j*Φ t A j)
  constructor
  · intro h t ht; rw [←q]; exact h t ht
  · intro h t ht; rw [q]; exact h t ht

noncomputable def literalA (D : Deck) : Matrix Stage Stage ℝ := D.A.submatrix Fin.rev Fin.rev
noncomputable def literalB (D : Deck) : Vec := w D.n ∘ Fin.rev

/-- Explicit real lower triangular tableau and checked order-12
failure from the literal cardinal support guards. -/
theorem literal_exact (D : Deck) :
    (literalA D).IsLowerTriangular ∧ HasOrder 11 (literalA D) (literalB D) ∧
      ¬HasOrder 12 (literalA D) (literalB D) := by
  refine ⟨?_,(relabel_order_iff Fin.revPerm _ _ _).2 D.exact_unrelabelled.1,
    fun h => D.exact_unrelabelled.2 ((relabel_order_iff Fin.revPerm _ _ _).1 h)⟩
  intro i j h
  change D.X.z*D.N (Fin.rev j) (Fin.rev i)=0
  have z : D.N (Fin.rev j) (Fin.rev i)=0 :=
    D.lower (show Fin.rev j<Fin.rev i from Fin.rev_lt_rev.mpr h)
  rw [z,mul_zero]

end RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.literal_exact
