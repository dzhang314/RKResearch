module
public import RKCert.ReviewedNative.PolynomialTrackingVectorStep
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace RKResearch.Certified.PolynomialTracking
open RKResearch FiniteRootedTree Polynomial RKResearch.FiniteSeries
open RKResearch.Certified.HeightUnroll RKResearch.Certified.CausalStageMerge
open RKResearch.Certified.AlgebraSampling
open scoped Matrix BigOperators FiniteRootedTree
noncomputable section

def tracking23Root : ℝ := Real.sqrt 1696839

theorem tracking23Root_sq : tracking23Root^2 = 1696839 :=
  Real.sq_sqrt (by norm_num)

theorem tracking23Root_bounds : 1302 < tracking23Root ∧ tracking23Root < 1303 := by
  have h := tracking23Root_sq
  have hn : 0 ≤ tracking23Root := Real.sqrt_nonneg _
  constructor <;> nlinarith

def tracking23Nodes : Fin 7 → ℝ :=
  ![0, -4/3, -2/3, (13776-4*tracking23Root)/10621,
     (13776+4*tracking23Root)/10621, -13/8, 3/2]

def tracking23Weights : Fin 7 → ℝ :=
  ![1918889/3674880, 884277/51069440, -46656/432005,
      7202092343749939/25336291835796480 +
        642048314576065105*tracking23Root/2866107206824070888448,
      7202092343749939/25336291835796480 -
        642048314576065105*tracking23Root/2866107206824070888448, 0, 0]

theorem tracking23Nodes_injective : Function.Injective tracking23Nodes := by
  intro i j h
  have hl := tracking23Root_bounds.1
  have hu := tracking23Root_bounds.2
  fin_cases i <;> fin_cases j <;> simp [tracking23Nodes] at h ⊢ <;> linarith

theorem primitiveOutput_moment (p d : ℕ) (c : Fin 7→ℝ)
    (hc : Function.Injective c) (hd : d<7) :
    ∑ j, primitiveOutput p c j*c j^d = if d<p then (1:ℝ)/(d+1) else 0 := by
  by_cases hdp : d<p
  · rw [ite_eq_left hdp]
    have h := primitiveRow_monomial p c hc d hdp hd 1
    simp only [one_pow] at h
    change ((d+1:ℕ):ℝ)*(∑ j, primitiveOutput p c j*c j^d)=1 at h
    push_cast at h
    have hne : (d:ℝ)+1≠0 := by positivity
    apply (eq_div_iff hne).mpr
    linarith
  · rw [ite_eq_right hdp]
    have he := sampledPrimitive_eval p c (fun j=>c j^d) 1
    have hh := sampledPrimitive_exact p c hc ((X:ℝ[X])^d)
      (lt_of_le_of_lt (natDegree_X_pow_le d) (by simpa using hd))
    simp only [eval_pow,eval_X] at hh
    change (sampledPrimitive p c (fun j=>c j^d)).eval 1 = _ at he
    rw [hh] at he
    have hz : integrate p ((X:ℝ[X])^d)=0 := by
      ext n
      cases n with
      | zero => simp
      | succ n =>
        rw [coeff_integrate_succ]
        by_cases h : n<p
        · rw [ite_eq_left h]
          have hne : n≠d := by omega
          simp [coeff_X_pow,hne]
        · simp [h]
    rw [hz,eval_zero] at he
    exact he.symm

theorem tracking23_moments : SameMoments tracking23Nodes tracking23Weights
    (primitiveOutput 5 tracking23Nodes) 6 := by
  intro d hd
  rw [primitiveOutput_moment 5 d _ tracking23Nodes_injective (by omega)]
  have h := tracking23Root_sq
  interval_cases d <;> simp [Fin.sum_univ_succ,tracking23Nodes,tracking23Weights]
  · ring
  · linear_combination (((-642048314576065105:ℝ)/3805115580459807113275776) * tracking23Root^0) * h
  · linear_combination (((-18038546897174247968593:ℝ)/50517665725079514187627521120) * tracking23Root^0) * h
  · linear_combination (((-642048314576065105:ℝ)/26827406383303476009339595090776) * tracking23Root^2 + ((-25863397991842216788709717:ℝ)/44712343972172460015565991817960) * tracking23Root^0) * h
  · linear_combination (((-40150690851173930184793:ℝ)/356167353996332773368994799323914870) * tracking23Root^2 + ((-20184974619460923116503157761:ℝ)/23744490266422184891266319954927658) * tracking23Root^0) * h
  · linear_combination (((-1284096629152130210:ℝ)/378285346679505038595209376361929983427) * tracking23Root^4 + ((-42142805422616697160358258:ℝ)/126095115559835012865069792120643327809) * tracking23Root^2 + ((-50242505366414613534781845964426:ℝ)/42031705186611670955023264040214442603) * tracking23Root^0) * h
  · linear_combination (((-498102678441388899207944:ℝ)/20088843335415115074598593931700291769890835) * tracking23Root^4 + ((-5343037713985500470600853519592:ℝ)/6696281111805038358199531310566763923296945) * tracking23Root^2 + ((-3676437353324787339307588074083176136:ℝ)/2232093703935012786066510436855587974432315) * tracking23Root^0) * h

/-- The initial stage, three six-node layers and four terminal nodes. -/
abbrev Tracking23Index := Σ l : Fin 5, Fin (if l.val=0 then 1 else if l.val=4 then 4 else 6)

def tracking23Keep : Tracking23Index ↪ TrackingStage 4 6 where
  toFun i := ⟨i.1,⟨i.2.val,by
    have h := i.2.isLt
    by_cases h0 : i.1.val=0
    · simpa [h0] using h
    · by_cases h4 : i.1.val=4 <;> simp [h0,h4] at h ⊢ <;> omega⟩⟩
  inj' := by
    intro i j h
    rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    have he : i=j := congrArg Sigma.fst h
    subst j
    have hh := congrArg (fun x : TrackingStage 4 6=>x.2.val) h
    have hk : k=l := Fin.ext hh
    subst l
    rfl

theorem tracking23Keep_range (i : TrackingStage 4 6)
    (hi : i.1.val<4 ∨ i.2.val<4) : i∈Set.range tracking23Keep := by
  rcases i with ⟨l,k⟩
  change l.val<4 ∨ k.val<4 at hi
  have hk : k.val < (if l.val=0 then 1 else if l.val=4 then 4 else 6) := by
    have h := k.isLt
    by_cases h0 : l.val=0
    · simpa [h0] using h
    · by_cases h4 : l.val=4
      · simp [h4] at h ⊢
        omega
      · simpa [h0,h4] using h
  exact ⟨⟨l,⟨k.val,hk⟩⟩,rfl⟩

theorem tracking23Weight_support (i : TrackingStage 4 6)
    (hi : i∉Set.range tracking23Keep) :
    foldedWeights (@redirect 4 6) (unrollOutput tracking23Weights 4) i=0 := by
  have h1 : ¬ i.1.val<4 := fun h=>hi (tracking23Keep_range i (Or.inl h))
  have h2 : ¬ i.2.val<4 := fun h=>hi (tracking23Keep_range i (Or.inr h))
  unfold foldedWeights
  apply Finset.sum_eq_zero
  intro j hj
  have he := (Finset.mem_filter.mp hj).2
  by_cases hj4 : j.1.val=4
  · have hj2 : j.2.val≠0 := by
      intro hz
      have h := congrArg (fun k : TrackingStage 4 6=>k.1.val) he
      simp [redirect,hz,origin] at h
      omega
    have hj0 : j.1.val≠0 := by omega
    have h : j.2.val-1=i.2.val := by
      rw [redirect,dite_eq_right (show ¬ (j.1.val=0 ∨ j.2.val=0) from fun h=>h.elim hj0 hj2)] at he
      exact congrArg (fun k : TrackingStage 4 6=>k.2.val) he
    have h5 : j.2.val=5 ∨ j.2.val=6 := by have := j.2.isLt;omega
    rcases h5 with h5|h6
    · have hh : j.2=5 := Fin.ext h5
      simp [unrollOutput,hj4,hh,tracking23Weights]
    · have hh : j.2=6 := Fin.ext h6
      simp [unrollOutput,hj4,hh,tracking23Weights]
  · simp [unrollOutput,hj4]

/-- A single chronological enumeration serves both scalar and vector
tracking certificates. -/
theorem exists_tracking23Embedding :
    ∃ g : Fin 23 ↪ TrackingStage 4 6,
      (∀ i j : Fin 23,i≤j→(g i).1≤(g j).1) ∧
      (∀ j : TrackingStage 4 6,j.1.val<4→j∈Set.range g) ∧
      (∀ j∉Set.range g,foldedWeights (@redirect 4 6) (unrollOutput tracking23Weights 4) j=0) := by
  have hcard : Fintype.card Tracking23Index=23 := by
    rw [Fintype.card_sigma]
    simp [Fin.sum_univ_succ]
  obtain ⟨e,he⟩ := exists_orderedLayerEquiv (J:=fun l : Fin 5=>Fin (if l.val=0 then 1 else if l.val=4 then 4 else 6))
  let f : Fin 23 ≃ Tracking23Index := (finCongr hcard.symm).trans e
  let g : Fin 23 ↪ TrackingStage 4 6 := f.toEmbedding.trans tracking23Keep
  have hm : ∀ i j : Fin 23,i≤j→(g i).1≤(g j).1 := by
    intro i j hij
    change (e ((finCongr hcard.symm) i)).1≤(e ((finCongr hcard.symm) j)).1
    exact he _ _ hij
  have hr : Set.range g=Set.range tracking23Keep := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨f j,rfl⟩
    · rintro ⟨j,rfl⟩; exact ⟨f.symm j,by simp [g]⟩
  exact ⟨g,hm,fun j hj=>by rw [hr]; exact tracking23Keep_range j (Or.inl hj),
    fun j hj=>tracking23Weight_support j (by rwa [hr] at hj)⟩

/-- A literal 23-stage fifth-order real ERK tableau tracks every
degree-five polynomial trajectory under arbitrary affine damping. -/
theorem exists_tracking23 :
    ∃ (A : Matrix (Fin 23) (Fin 23) ℝ) (b : Fin 23→ℝ),
      (∀ i j,i≤j→A i j=0) ∧ HasOrder 5 A b ∧ ¬ HasOrder 6 A b ∧
      TracksPolynomials 5 1 A b := by
  obtain ⟨g,hm,he,hz⟩ := exists_tracking23Embedding
  have H := compressed_tracking_tableau 5 1 (by decide) tracking23Nodes
    tracking23Nodes_injective (by rfl) (by decide) tracking23Weights tracking23_moments g hm he hz
  exact ⟨_,_,H⟩

/-- The identical 23-stage tableau works for every vector coordinate type
and affine matrix damping (and the scalar specialization). -/
theorem exists_tracking23_both (ν : Type*) :
    ∃ (A : Matrix (Fin 23) (Fin 23) ℝ) (b : Fin 23→ℝ),
      (∀ i j,i≤j→A i j=0) ∧ HasOrder 5 A b ∧ ¬ HasOrder 6 A b ∧
      TracksPolynomials 5 1 A b ∧ Vector.TracksVector (ν:=ν) 5 6 A b := by
  obtain ⟨g,hm,he,hz⟩ := exists_tracking23Embedding
  have H := compressed_tracking_tableau 5 1 (by decide) tracking23Nodes
    tracking23Nodes_injective (by rfl) (by decide) tracking23Weights tracking23_moments g hm he hz
  have V := Vector.compressed_vector_tracking (ν:=ν) 5 6 (by decide) (by decide) tracking23Nodes
    tracking23Nodes_injective (by rfl) (by decide) tracking23Weights tracking23_moments g hm he hz
  exact ⟨_,_,H.1,H.2.1,H.2.2.1,H.2.2.2,V.2.2.2⟩

end
end RKResearch.Certified.PolynomialTracking
