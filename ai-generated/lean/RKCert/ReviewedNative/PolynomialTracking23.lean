module
public import RKCert.ReviewedNative.PolynomialTrackingCompressedGrid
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
    ∑ j, primitiveOutput p c j*c j^d = if d<p then (1:ℝ)/(d+1) else 0 :=
  primitiveOutput_moment_general p d 7 c hc hd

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

def tracking23Keep : Tracking23Index ↪ TrackingStage 4 6 :=
  compressedKeep 4 6 4 (by decide)

theorem tracking23Keep_range (i : TrackingStage 4 6)
    (hi : i.1.val<4 ∨ i.2.val<4) : i∈Set.range tracking23Keep :=
  compressedKeep_range 4 6 4 (by decide) i hi

private theorem tracking23_zero_tail (i : Fin 7) (hi : 4 < i.val) :
    tracking23Weights i=0 := by
  fin_cases i <;> simp [tracking23Weights] at hi ⊢

theorem tracking23Weight_support (i : TrackingStage 4 6)
    (hi : i∉Set.range tracking23Keep) :
    foldedWeights (@redirect 4 6) (unrollOutput tracking23Weights 4) i=0 :=
  compressedWeight_support 4 6 4 (by decide) (by decide)
    tracking23Weights tracking23_zero_tail i hi

/-- A single chronological enumeration serves both scalar and vector
tracking certificates. -/
theorem exists_tracking23Embedding :
    ∃ g : Fin 23 ↪ TrackingStage 4 6,
      (∀ i j : Fin 23,i≤j→(g i).1≤(g j).1) ∧
      (∀ j : TrackingStage 4 6,j.1.val<4→j∈Set.range g) ∧
      (∀ j∉Set.range g,foldedWeights (@redirect 4 6) (unrollOutput tracking23Weights 4) j=0) :=
  exists_compressedEmbedding 4 6 4 (by decide) (by decide)
    tracking23Weights tracking23_zero_tail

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
