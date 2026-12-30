module
public import RKCert.ReviewedNative.OrderThreePrefixRing

@[expose] public section
namespace RKResearch.Certified.OrderThreeDeterminantIdeal
open RKResearch FiniteRootedTree PrefixRowModule OrderThreePrefixRing
open scoped Classical Matrix BigOperators
noncomputable section
variable {R : Type*} [CommRing R]

/-- Separate the three free coordinates from the Boolean defect. -/
def changeCoords : Matrix (Fin 4) (Fin 4) R :=
  !![1,0,0,0;0,1,0,-1;0,0,0,1;0,0,1,0]

def coordinates (f : Prefix R 3) : Fin 4→R :=
  ![read3 f 0,read3 f 1,read3 f 3,delta f]

theorem read_change (f : Prefix R 3) :
    read3 f ᵥ* changeCoords=coordinates f := by
  funext i
  fin_cases i <;> simp [changeCoords,coordinates,delta,Matrix.vecMul,dotProduct,Fin.sum_univ_succ] <;> ring

def coordProbe {s : ℕ} (A : Matrix (Fin s) (Fin s) R) :
    Matrix (Fin s) (Fin 4) R := probe3 A*changeCoords

theorem coordProbe_output {s : ℕ} (A : Matrix (Fin s) (Fin s) R) (b : Fin s→R) :
    b ᵥ* coordProbe A=coordinates (outputPrefix A b 3) := by
  rw [coordProbe,←Matrix.vecMul_vecMul,←read3_output,read_change]

theorem coordProbe_defect {s : ℕ} (A : Matrix (Fin s) (Fin s) R) (i : Fin s) :
    coordProbe A i 3∈defectIdeal R := by
  have h : coordProbe A i 3=delta (stagePrefix A i 3) := by
    simp [coordProbe,Matrix.mul_apply,changeCoords,probe3,delta,Fin.sum_univ_succ]
    ring
  rw [h]
  exact feasible_delta_mem _ (stagePrefix_mem A i 3)

/-- If four actual stage rows generate the feasible module, then the
defect ideal is principal. No domain or triangularity is assumed.
The last column vanishes modulo the defect ideal, and every element
of the ideal is a determinant of four feasible coordinate rows. -/
theorem principal_of_four_coordinate_rows (M : Matrix (Fin 4) (Fin 4) R)
    (hdef : ∀ i,M i 3∈defectIdeal R)
    (hcover : ∀ f∈feasible R 3, ∃ b : Fin 4→R,b ᵥ* M=coordinates f) :
    defectIdeal R=Ideal.span ({M.det}:Set R) := by
  have hM : M.det∈defectIdeal R := by
    let J := defectIdeal R
    have hz : (M.map (Ideal.Quotient.mk J)).det=0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero 3
      intro i
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hdef i)
    change ((Ideal.Quotient.mk J).mapMatrix M).det=0 at hz
    rw [←RingHom.map_det] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  apply le_antisymm
  · intro x hx
    let f : Fin 4→Prefix R 3 := ![e0,e1,e3,x • eB]
    have hf (i : Fin 4) : f i∈feasible R 3 := by
      fin_cases i
      · exact mem_e0
      · exact mem_e1
      · exact mem_e3
      · exact ideal_basis_mem x hx
    have hpre (i : Fin 4) : ∃ b : Fin 4→R,b ᵥ* M=coordinates (f i) := hcover _ (hf i)
    choose b hb using hpre
    let W : Matrix (Fin 4) (Fin 4) R := Matrix.of b
    have hv : W*M = Matrix.diagonal ![1,1,1,x] := by
      ext i j
      change (b i ᵥ* M) j=_
      rw [hb]
      fin_cases i <;> fin_cases j <;>
        simp [f,coordinates,delta,read_e0,read_e1,read_e3,read_eB,
          Matrix.diagonal,show read3 (x • (eB:Prefix R 3))=x • read3 eB from read3Linear.map_smul x eB]
    have hd := congrArg Matrix.det hv
    rw [Matrix.det_mul,Matrix.det_diagonal,Fin.prod_univ_succ] at hd
    simp [Fin.prod_univ_succ] at hd
    exact Ideal.mem_span_singleton.mpr ⟨W.det,by rw [←hd,mul_comm]⟩
  · exact Ideal.span_le.mpr (by simpa using hM)


theorem four_stage_defect_principal (A : Matrix (Fin 4) (Fin 4) R)
    (h : (outputMap A 3).range=feasible R 3) :
    defectIdeal R=Ideal.span ({(coordProbe A).det}:Set R) := by
  apply principal_of_four_coordinate_rows _ (coordProbe_defect A)
  intro f hf
  rw [←h] at hf
  obtain ⟨b,hb⟩ := hf
  exact ⟨b,by rw [coordProbe_output]; exact congrArg coordinates hb⟩

/-- Extend a finite list of coordinates by zeros. -/
def padRows {s : ℕ} (A : Matrix (Fin s) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of (fun i j=>if h:i.val<s then A ⟨i.val,h⟩ j else 0)
def padVector {s : ℕ} (b : Fin s→R) : Fin 4→R :=
  fun i=>if h:i.val<s then b ⟨i.val,h⟩ else 0

theorem padRows_pair {s : ℕ} (hs : s≤4) (A : Matrix (Fin s) (Fin 4) R) (b : Fin s→R) :
    padVector b ᵥ* padRows A=b ᵥ* A := by
  classical
  funext j
  change (∑ i:Fin 4,padVector b i*padRows A i j)=∑ i:Fin s,b i*A i j
  let S : Finset (Fin 4) := Finset.univ.filter (fun i=>i.val<s)
  have hsum : (∑ i ∈ S,padVector b i*padRows A i j)=
      ∑ i:Fin 4,padVector b i*padRows A i j := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    have hn : ¬i.val<s := fun h=>hi (by simp [S,h])
    simp [padRows,padVector,hn]
  rw [←hsum]
  symm
  apply Finset.sum_bij (fun i _=>Fin.castLE hs i)
  · intro i hi
    simp [S,i.isLt]
  · intro i _ k _ h
    exact Fin.ext (congrArg (fun j : Fin 4=>j.val) h)
  · intro i hi
    have hi' : i.val<s := by simpa [S] using hi
    exact ⟨⟨i.val,hi'⟩,by simp,Fin.ext rfl⟩
  · intro i _
    simp [padRows,padVector,Fin.castLE,i.isLt]

theorem padded_defect_principal {s : ℕ} (hs : s≤4)
    (A : Matrix (Fin s) (Fin s) R) (h : (outputMap A 3).range=feasible R 3) :
    defectIdeal R=Ideal.span {(padRows (coordProbe A)).det} := by
  let M := padRows (coordProbe A)
  refine principal_of_four_coordinate_rows M ?_ ?_
  · intro i
    by_cases hi : i.val<s
    · simpa [M,padRows,hi] using coordProbe_defect A ⟨i.val,hi⟩
    · simp [M,padRows,hi]
  · intro f hf
    rw [←h] at hf
    obtain ⟨b,hb⟩ := hf
    refine ⟨padVector b,?_⟩
    rw [show M=padRows (coordProbe A) from rfl,padRows_pair hs,coordProbe_output]
    exact congrArg coordinates hb

theorem at_most_four_stage_defect_principal {s : ℕ} (hs : s≤4)
    (A : Matrix (Fin s) (Fin s) R) (h : (outputMap A 3).range=feasible R 3) :
    ∃ g : R,defectIdeal R=Ideal.span {g} :=
  ⟨_,padded_defect_principal hs A h⟩

theorem at_most_three_stage_defect_zero {s : ℕ} (hs : s≤3)
    (A : Matrix (Fin s) (Fin s) R) (h : (outputMap A 3).range=feasible R 3) :
    defectIdeal R=⊥ := by
  have hdet : (padRows (coordProbe A)).det=0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero 3
    intro j
    simp [padRows,show ¬(3:ℕ)<s by omega]
  rw [padded_defect_principal (by omega : s≤4) A h,hdet]
  simp

/-- The four-stage chart over a principal defect ideal. Its determinant
can be a nonunit: divide the defect coordinate by the principal
generator in the target module, not in the coefficient ring. -/
theorem principal_pair_upper (x y d u v a b : R)
    (hx : x^2-x=d*u) (hy : y^2-y=d*v) (hab : a*u+b*v=1)
    (hJ : defectIdeal R=Ideal.span {d}) :
    (outputMap (pairTableau x y a b) 3).range=feasible R 3 := by
  let A := pairTableau x y a b
  have hprobe : probe3 A=!![1,0,0,0;1,1,1,0;1,x,x^2,-b;1,y,y^2,a] := by
    rw [probe_four_chart A (pairTableau_lower x y a b)]
    have he : clock3 A=![0,1,x,y] := by
      funext i
      fin_cases i <;> simp [A,clock3,pairTableau,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    rw [he]
    simp [A,pairTableau,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    exact outputPrefix_mem A w 3
  · intro f hf
    have hδ := feasible_delta_mem f hf
    rw [hJ,Ideal.mem_span_singleton] at hδ
    obtain ⟨k,hk⟩ := hδ
    let L := read3 f 3
    let C := read3 f 1
    let T := read3 f 0
    let z := a*k-v*L
    let w := b*k+u*L
    let t := C-x*z-y*w
    let out : Fin 4→R := ![T-t-z-w,t,z,w]
    refine ⟨out,read3_injective ?_⟩
    change read3 (outputPrefix A out 3)=read3 f
    rw [read3_output,hprobe]
    have hz : -b*z+a*w=L := by
      dsimp [z,w]
      linear_combination L*hab
    have hw : u*z+v*w=k := by
      dsimp [z,w]
      linear_combination k*hab
    have hbush : read3 f 2=C+d*k := by
      unfold delta at hk
      dsimp [C]
      linear_combination hk
    funext i
    fin_cases i <;> simp [out,Matrix.vecMul,dotProduct,Fin.sum_univ_succ] <;>
      first
      | (dsimp [T,t,C]; ring; done)
      | (dsimp [t,C]; ring; done)
      | (rw [hbush]; dsimp [t]; linear_combination z*hx+w*hy+d*hw; done)
      | (dsimp [L] at hz; linear_combination hz;done)

/-- If a nonzero principal defect ideal in a domain is generated by
two actual defects, the four-stage universal explicit tableau exists. -/
theorem principal_generated_by_pair [IsDomain R] (x y d : R)
    (hd : d≠0)
    (hJ : defectIdeal R=Ideal.span {d})
    (hpair : defectIdeal R=Ideal.span {x^2-x,y^2-y}) :
    ∃ A : Matrix (Fin 4) (Fin 4) R,(∀ i j,i≤j→A i j=0) ∧
      (outputMap A 3).range=feasible R 3 := by
  have hx : x^2-x∈defectIdeal R := Ideal.subset_span ⟨x,rfl⟩
  have hy : y^2-y∈defectIdeal R := Ideal.subset_span ⟨y,rfl⟩
  rw [hJ,Ideal.mem_span_singleton] at hx hy
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have hm : d∈defectIdeal R := by rw [hJ]; exact Ideal.subset_span (by simp)
  rw [hpair,Ideal.mem_span_pair] at hm
  obtain ⟨a,b,hab⟩ := hm
  have hab' : a*u+b*v=1 := by
    apply mul_left_cancel₀ hd
    calc
      d*(a*u+b*v)=a*(d*u)+b*(d*v) := by ring
      _=d := by rw [←hu,←hv,hab]
      _=d*1 := by ring
  exact ⟨pairTableau x y a b,pairTableau_lower x y a b,principal_pair_upper x y d u v a b hu hv hab' hJ⟩

end
end RKResearch.Certified.OrderThreeDeterminantIdeal
