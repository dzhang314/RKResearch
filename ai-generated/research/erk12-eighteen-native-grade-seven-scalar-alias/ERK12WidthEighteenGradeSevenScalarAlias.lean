module
public import ERK12WidthEighteenDelayedModelSpill
public import ERK12NativeCoprimeAnchoredNumerator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The canonical polynomial of the literal normalized unit terminal. -/
def sharpTerminalPolynomial : K[X] := X * originalLobattoPolynomial

theorem sharp_terminal_polynomial_degree :
    (sharpTerminalPolynomial (K:=K)).natDegree ≤ 6 := by
  exact natDegree_mul_le_of_le (by rw [natDegree_X]) original_lobatto_poly_degree_le

theorem sharp_terminal_polynomial_eval (x : K) :
    (sharpTerminalPolynomial (K:=K)).eval x=x*originalLobattoClockD x := by
  simp only [sharpTerminalPolynomial,eval_mul,eval_X,original_lobatto_poly_eval]

private theorem actual_unit_six_eval :
    evalNodes A sharpTerminalPolynomial=unitSixModel A := by
  ext i
  rw [evalNodes_apply,sharp_terminal_polynomial_eval,unitSixModel_at]
  rfl

private theorem sharp_terminal_polynomial_jets :
    (sharpTerminalPolynomial (K:=K)).coeff 0=0 ∧
      (sharpTerminalPolynomial (K:=K)).coeff 1= -1 := by
  constructor
  · rw [coeff_zero_eq_eval_zero,sharp_terminal_polynomial_eval,zero_mul]
  · change ((X:K[X])*originalLobattoPolynomial).coeff (0+1)= -1
    rw [coeff_X_mul,coeff_zero_eq_eval_zero,original_lobatto_poly_eval]
    norm_num [originalLobattoClockD]

/-- At grade seven, the two terminal aliases are genuinely paid original
pure vectors; the strict zero last column is only used for the primitive. -/
theorem actual_sharp_grade_seven_terminal_aliases
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    evalNodes A ((X-1)*sharpTerminalPolynomial) ∈ zeroSpace A 7 ∧
      evalNodes A (primitive sharpTerminalPolynomial) ∈ zeroSpace A 7 := by
  let t := Fin.last 17
  let T := sharpNormalizedTerminal b
  let F := sharpTerminalPolynomial (K:=K)
  let E := evalNodes A F
  have phys := actual_sharp_protected_successors_native strict ho f6
  have unit : diag (nodes A) (coordinate (K:=K) t)=coordinate t := by
    ext i
    rw [diag_apply]
    by_cases h : i=t
    · subst i
      rw [show nodes A t=1 from phys.lastUnit,one_mul]
    · simp [coordinate,h]
  have killed : mat A (coordinate (K:=K) t)=0 := by
    ext i
    simp only [mat_apply,Matrix.mulVec,dotProduct,Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j=t
    · subst j
      rw [strict i t (Fin.le_last i),zero_mul]
    · rw [show coordinate (K:=K) t j=0 by simp [coordinate,h],mul_zero]
  have unitT : diag (nodes A) T=T := by
    change diag (nodes A) (((42:K)*b t)⁻¹ • coordinate t)=_
    rw [map_smul,unit]
  have killT : mat A T=0 := by
    change mat A (((42:K)*b t)⁻¹ • coordinate t)=0
    rw [map_smul,killed,smul_zero]
  have off (i : Fin 18) (hi : nodes A i≠1) : coordinate (K:=K) t i=0 := by
    have e : i≠t := fun h=>hi (h ▸ phys.lastUnit)
    simp [coordinate,e]
  have mass : row b (coordinate (K:=K) t)≠0 := by rw [row_coordinate]; exact phys.lastLive
  have paid := actual_unit_clock_marker_normalized strict ho phys.lastAxis off mass
  rw [row_coordinate,←actual_unit_six_eval] at paid
  change T-E∈zeroSpace A 6 at paid
  constructor
  · have e := (zeroSpace A 7).sub_mem (zeroSpace_mono A (by decide : 6 ≤ 7) paid)
      (diag_zeroSpace A 6 paid)
    rw [map_sub,unitT] at e
    have model : evalNodes A ((X-1)*F)=diag (nodes A) E-E := by
      rw [sub_mul,one_mul,map_sub]
      apply congrArg (fun v : Fin 18→K=>v-E)
      funext i
      simp only [evalNodes_apply,eval_mul,eval_X,diag_apply,E]
    rw [model]
    convert e using 1
    abel
  · have neg : mat A (T-E)∈zeroSpace A 7 := mat_zeroSpace_charZero A 6 paid
    rw [map_sub,killT,zero_sub] at neg
    have exit := (zeroSpace A 7).sub_mem
      ((zeroSpace A 7).neg_mem (primitive_defect A F sharp_terminal_polynomial_degree)) neg
    change -(mat A E-evalNodes A (primitive F))-(-mat A E) ∈ zeroSpace A 7 at exit
    convert exit using 1
    abel

omit [CharZero K] in
private theorem zero_jet_grade_seven_detect
    (ho : HasOrder 12 A b) {P : K[X]} (pD : P.natDegree ≤ 7)
    (pp : evalNodes A P∈zeroSpace A 7)
    (p0 : P.coeff 0=0) (p1 : P.coeff 1=0) (p2 : P.coeff 2=0) : P=0 := by
  let a (j : Fin 5) := P.coeff (j.val+3)
  have sys (i : Fin 5) : (∑ j : Fin 5,a j/((i.val+j.val+4:ℕ):K))=0 := by
    have pay : i.val+7+1≤12 := by have := i.isLt; omega
    have test := probe_coeffEval ho pay (fun j : Fin 8=>P.coeff j.val)
    rw [←evalNodes_eq_coeffEval A P pD,probe_zeroSpace ho pay pp] at test
    symm at test
    rw [Fin.sum_univ_succ] at test
    simp only [Fin.val_zero,p0,zero_div,zero_add] at test
    rw [Fin.sum_univ_succ] at test
    simp only [Fin.val_succ,Fin.val_zero,p1,zero_div,zero_add] at test
    rw [Fin.sum_univ_succ] at test
    simp only [Fin.val_zero,Nat.reduceAdd,p2,zero_div,zero_add] at test
    dsimp only [a]
    convert test using 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.val_succ,Nat.add_assoc,Nat.reduceAdd]
  have all := moments_detect ho (n:=5) (d:=4) (by decide) (by decide)
    (fun (i j : Fin 5)=>by have := i.isLt; have := j.isLt; omega) a sys
  ext n
  rw [coeff_zero]
  by_cases top : n ≤ 7
  · by_cases lo : n < 3
    · interval_cases n <;> assumption
    · let j : Fin 5 := ⟨n-3,by omega⟩
      have eq : n=j.val+3 := by change n=(n-3)+3; omega
      rw [eq]
      exact all j
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Any genuine degree-seven scalar alias of the original sharp method
is a linear combination of `(X-1) X D` and `J(X D)`. The origin and
five ordinary paid moments kill the remaining X³ coefficient band. -/
theorem actual_sharp_grade_seven_scalar_alias
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {P : K[X]} (pD : P.natDegree ≤ 7) (pp : evalNodes A P∈zeroSpace A 7) :
    ∃ a b : K,P=a • ((X-1)*sharpTerminalPolynomial)+b • primitive sharpTerminalPolynomial := by
  let F := sharpTerminalPolynomial (K:=K)
  let L := (X-1)*F
  let R := primitive F
  obtain ⟨Lp,Rp⟩ := actual_sharp_grade_seven_terminal_aliases strict ho f6
  have one : (X - (1:K[X])).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have Ld : L.natDegree≤7 := natDegree_mul_le_of_le one sharp_terminal_polynomial_degree
  have Rd : R.natDegree≤7 := primitive_natDegree_le sharp_terminal_polynomial_degree
  have c0 : nodes A (0:Fin 18)=0 := by
    have zr (j : Fin 18) : A 0 j=0 := strict 0 j (Fin.zero_le j)
    simp [nodes,Matrix.mulVec,dotProduct,zr]
  have p0 : P.coeff 0=0 := by
    have h := origin_zeroSpace strict 7 pp
    change (evalNodes A P) 0=0 at h
    rwa [evalNodes_apply,c0,←coeff_zero_eq_eval_zero] at h
  obtain ⟨f0,f1⟩ := sharp_terminal_polynomial_jets (K:=K)
  have ll0 : L.coeff 0=0 := by
    simp only [L,coeff_zero_eq_eval_zero,eval_mul]
    rw [show F.eval 0=0 by rwa [←coeff_zero_eq_eval_zero],mul_zero]
  have ll1 : L.coeff 1=1 := by
    dsimp only [L]
    rw [sub_mul,one_mul,coeff_sub]
    change ((X:K[X])*F).coeff (0+1)-F.coeff 1=1
    rw [coeff_X_mul]
    rw [f0,f1,zero_sub,neg_neg]
  have rr0 : R.coeff 0=0 := primitive_coeff_zero F
  have rr1 : R.coeff 1=0 := by
    change (primitive F).coeff (0+1)=0
    rw [primitive_coeff_succ,f0,zero_div]
  have rr2 : R.coeff 2≠0 := by
    change (primitive F).coeff (1+1)≠0
    rw [primitive_coeff_succ,f1]
    norm_num
  let a := P.coeff 1
  let b := (P.coeff 2-a*L.coeff 2)/R.coeff 2
  let H := P-(a•L+b•R)
  have h0 : H.coeff 0=0 := by
    simp only [H,coeff_sub,coeff_add,smul_eq_C_mul,coeff_C_mul,p0,ll0,rr0,mul_zero,add_zero,sub_zero]
  have h1 : H.coeff 1=0 := by
    simp only [H,coeff_sub,coeff_add,smul_eq_C_mul,coeff_C_mul,ll1,rr1,mul_zero,mul_one,add_zero,a,sub_self]
  have h2 : H.coeff 2=0 := by
    simp only [H,coeff_sub,coeff_add,smul_eq_C_mul,coeff_C_mul,b,div_mul_cancel₀ _ rr2]
    abel
  have Hd : H.natDegree≤7 := (natDegree_sub_le _ _).trans (max_le pD
    (natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans Ld)
      ((natDegree_smul_le _ _).trans Rd)))
  have Hp : evalNodes A H∈zeroSpace A 7 := by
    simp only [H,map_sub,map_add,map_smul]
    exact (zeroSpace A 7).sub_mem pp
      ((zeroSpace A 7).add_mem ((zeroSpace A 7).smul_mem a Lp) ((zeroSpace A 7).smul_mem b Rp))
  exact ⟨a,b,sub_eq_zero.mp (zero_jet_grade_seven_detect ho Hd Hp h0 h1 h2)⟩

#print axioms actual_sharp_grade_seven_terminal_aliases
#print axioms actual_sharp_grade_seven_scalar_alias
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
