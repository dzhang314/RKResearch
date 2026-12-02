module

public import ERK12WidthEighteenCyclicCommonCubic

@[expose] public section

/-! # One actual residual singleton earns twelve distinct active clocks -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint
open RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- An actual two-mark or one-mark cubic profile supplies a
nonzero residual clock with a singleton original active fibre.
The exact degree-ten residual annihilation then forces at least
twelve distinct active clocks. No accumulated coefficient of an
unproved repeated-clock fibre is assumed to be nonzero. -/
theorem CyclicActualHeadFrame.paid_cubic_twelve_active_clocks
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} (r4 : r≤4) {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w)
    {v : Fin 18→K} {P H : K[X]} (T : CyclicPaidCubicProfile A b r U w v P H) :
    12≤(weightedSites (nodes A) (firstSeed A b)).card := by
  classical
  let c := nodes A
  let g := firstSeed A b
  let S := weightedSites c g
  let G := weightedSites (reflectedClock A) g
  have toClock (i : Fin 18) : 1-reflectedClock A i=c i := by simp [reflectedClock,c]
  have reflected : S=G.image (fun y : K=>1-y) := by
    ext x
    constructor
    · intro a
      obtain ⟨i,gi,hi⟩ := mem_weightedSites.mp a
      exact Finset.mem_image.mpr ⟨reflectedClock A i,
        mem_weightedSites.mpr ⟨i,gi,rfl⟩,(toClock i).trans hi⟩
    · intro a
      obtain ⟨y,hy,ex⟩ := Finset.mem_image.mp a
      obtain ⟨i,gi,e⟩ := mem_weightedSites.mp hy
      exact mem_weightedSites.mpr ⟨i,gi,(toClock i).symm.trans (by rw [e,ex])⟩
  have six : 6≤S.card := by
    rw [reflected,Finset.card_image_of_injective _ (fun a b e=>(sub_right_inj (a:=1)).mp e)]
    exact (actual_minimum_nonaligned_cyclic_flags strict ho f6 nonaligned noEigen escape).2
  obtain ⟨u,hu,Q,dQ,model⟩ := HeadFiber.exists_poly T.chain
  have qn : Q≠0 := by
    intro h
    apply T.outside
    have vu : v=u := by simpa only [h,map_zero,add_zero] using model
    exact vu.symm ▸ hu
  have qShort : Q.natDegree≤1 := by
    have h := (natDegree_lt_iff_degree_lt qn).mpr dQ
    omega
  have live : ∃ x∈S,Q.eval x≠0 := by
    by_contra! all
    apply qn
    have short : Q.natDegree < S.card := by omega
    exact eq_zero_of_degree_lt_of_eval_finset_eq_zero S
      (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr short)) all
  obtain ⟨x,hx,xq⟩ := live
  obtain ⟨i,ig,ix⟩ := mem_weightedSites.mp hx
  have special (j : Fin 18) (jg : g j≠0) (jx : c j=x) : j=i := by
    have out (k : Fin 18) (kg : g k≠0) : cyclicInternalNullWeights A b k≠0 :=
      fun ht=>kg ((cyclic_internal_null_weights_zero k).mp ht).2.2
    have taps (k : Fin 18) (kg : g k≠0) : v k=Q.eval (c k)*w k := by
      have e := congrFun model k
      simpa only [Pi.add_apply,weightedEval_apply,M.core_read_zero (out k kg) hu,zero_add] using e
    have hx' : c i=c j := ix.trans jx.symm
    have wi : w i=w j := by
      apply mul_left_cancel₀ xq
      calc
        Q.eval x*w i=v i := by rw [←ix]; exact (taps i ig).symm
        _=v j := by rw [T.active i ig,T.active j jg,show nodes A i=nodes A j from hx']
        _=Q.eval x*w j := by rw [←jx]; exact taps j jg
    have every (z : Fin 18→K) (z5 : z∈treeSpace A 5) : z j=z i := by
      rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at z5
      obtain ⟨_,⟨p,rfl⟩,f,hf,rfl⟩ := Submodule.mem_sup.mp z5
      rw [M.head.five] at hf
      obtain ⟨u,hu,Q,_,he⟩ := HeadFiber.exists_poly hf
      have ui := M.core_read_zero (out i ig) hu
      have uj := M.core_read_zero (out j jg) hu
      have clocks : nodes A j=nodes A i := hx'.symm
      simp only [he,Pi.add_apply,coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        normTree_clockTree,weightedEval_apply,ui,uj,zero_add,clocks,←wi]
    by_contra different
    have yEq : reflectedClock A j=reflectedClock A i := by
      simp [reflectedClock,show nodes A i=nodes A j from hx']
    obtain ⟨z,z5,read⟩ := actual_minimum_cyclic_full_fibre strict ho f6 nonaligned noEigen escape
      (reflectedClock A j) (coordinate (K:=K) j)
    have eq := (read j rfl).symm.trans ((every z z5).trans (read i yEq.symm))
    exact (one_ne_zero : (1:K)≠0) (by simpa [coordinate,Ne.symm different] using eq)
  change 12≤S.card
  by_contra! small
  let L := Lagrange.basis S id x
  have lDegree : L.natDegree≤10 := by
    change (Lagrange.basis S id x).natDegree≤10
    rw [Lagrange.natDegree_basis (Set.injOn_id _) hx]
    omega
  have paid := mem_annih.mp (reflectedStageRow_annih ho 10 0 (by decide)) _
    (evalNodes_mem_treeSpace A L lDegree)
  change row g (evalNodes A L)=0 at paid
  simp only [row_apply,dotProduct,evalNodes_apply] at paid
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at paid
  · have e : L.eval x=1 := Lagrange.eval_basis_self (Set.injOn_id _) hx
    change g i*L.eval (c i)=0 at paid
    rw [ix,e,mul_one] at paid
    exact ig paid
  · intro j _ ji
    change g j*L.eval (c j)=0
    by_cases jg : g j=0
    · rw [jg,zero_mul]
    · have jx : c j≠x := fun e=>ji (special j jg e)
      have jS : c j∈S := mem_weightedSites.mpr ⟨j,jg,rfl⟩
      have e : L.eval (c j)=0 := Lagrange.eval_basis_of_ne (v:=id) jx.symm jS
      rw [e,mul_zero]

#print axioms CyclicActualHeadFrame.paid_cubic_twelve_active_clocks

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
