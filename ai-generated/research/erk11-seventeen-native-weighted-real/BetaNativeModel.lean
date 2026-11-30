module

public import BetaTablesModel
public import LeakBetaMoments
public import ReviewedEndpoint

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards Polynomial Finset
set_option maxRecDepth 125000
set_option maxHeartbeats 0

theorem factorialPositive (n : Nat) : 0<fact n := by
  induction n with
  | zero=>decide
  | succ n ih=>exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem factorialNZ (n : Nat) : (fact n:ℝ)≠0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (factorialPositive n))

noncomputable def Mpow (m k : Nat) : ℝ := (fact k:ℝ)/(fact (k+m+1):ℝ)

theorem momentReal (m k : Nat) : moment arReal m k=Mpow m k := by
  simp [moment,arReal,Mpow]

theorem scalarUnary (m k : Nat) :
    ((k+1:Nat):ℝ)*Mpow (m+1) k=Mpow m (k+1) := by
  have d : k+(m+1)+1=(k+1)+m+1 := by omega
  rw [Mpow,Mpow,d,show fact (k+1)=(k+1)*fact k by rfl,Nat.cast_mul]
  ring

theorem scalarComplement (m k : Nat) :
    Mpow m k-((m+1:Nat):ℝ)*Mpow (m+1) k=Mpow m (k+1) := by
  rw [←scalarUnary]
  unfold Mpow
  let n:=k+m+1
  have a : k+(m+1)+1=n+1 := by dsimp[n];omega
  rw [a,show fact (n+1)=(n+1)*fact n by rfl,Nat.cast_mul]
  have d2 : ((n+1:Nat):ℝ)≠0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have d : (fact n:ℝ)≠0 := factorialNZ n
  change (fact k:ℝ)/(fact n:ℝ)-((m+1:Nat):ℝ)*
    ((fact k:ℝ)/(((n+1:Nat):ℝ)*(fact n:ℝ)))=
    ((k+1:Nat):ℝ)*((fact k:ℝ)/(((n+1:Nat):ℝ)*(fact n:ℝ)))
  field_simp [d,d2]
  dsimp only [n]
  simp only [Nat.cast_add,Nat.cast_one]
  ring

theorem momentsOne (k : Nat) : Mpow 1 k=simpleMoment arReal k := by
  have e : k+1+1=(k+1)+1 := rfl
  unfold Mpow simpleMoment
  rw [e,show fact ((k+1)+1)=((k+1)+1)*fact (k+1) by rfl,show fact (k+1)=(k+1)*fact k by rfl]
  simp only [arReal,Nat.cast_mul,Nat.cast_add,Int.cast_one,Nat.cast_one]
  field_simp [factorialNZ k]

noncomputable def scalarModel (m n : Nat) : ℝ := Mpow m (n-1)

theorem modelUnary (m n : Nat) (hn:0<n) :
    (n:ℝ)*scalarModel (m+1) n=scalarModel m (1+n) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa [scalarModel,Nat.add_comm,Nat.add_assoc] using scalarUnary m k

theorem modelComplement (m n : Nat) (hn:0<n) :
    scalarModel m n-((m+1:Nat):ℝ)*scalarModel (m+1) n=scalarModel m (n+1) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa [scalarModel,Nat.add_comm,Nat.add_assoc] using scalarComplement m k

theorem modelFirstBeta (n : Nat) (hn:0<n) :
    scalarModel 1 n=ERKEndpoint.Reviewed.beta n := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [scalarModel,show k+1-1=k by omega,momentsOne]
  simp [simpleMoment,arReal,ERKEndpoint.Reviewed.beta,Nat.cast_succ,Nat.cast_mul]

noncomputable def betaPoly (m n : Nat) : ℝ[X] →ₗ[ℝ] ℝ :=
  ∑ k∈range n,(Mpow m k) • Polynomial.lcoeff ℝ k

theorem beta_apply (m n : Nat) (P : ℝ[X]) :
    betaPoly m n P=∑ k∈range n,P.coeff k*Mpow m k := by
  simp [betaPoly,LinearMap.sum_apply,LinearMap.smul_apply,mul_comm]

theorem betaOne (n : Nat) (P : ℝ[X]) : betaPoly 1 n P=mu n P := by
  rw [beta_apply,mu_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [momentsOne]

theorem betaCap (m a b : Nat) (ab:a≤b) (P : ℝ[X]) (hp:P.natDegree<a) :
    betaPoly m b P=betaPoly m a P := by
  rw [beta_apply,beta_apply]
  symm
  apply Finset.sum_subset (range_mono ab)
  intro k _ hk
  have ha : a≤k := Nat.le_of_not_gt (by simpa [mem_range] using hk)
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp ha),zero_mul]

theorem betaComplement (m n : Nat) (P : ℝ[X]) (hp:P.natDegree<n) :
    betaPoly m (n+1) P-((m+1:Nat):ℝ)*betaPoly (m+1) (n+1) P=
        betaPoly m (n+1) (X*P) := by
  rw [betaCap m n (n+1) (by omega) P hp,betaCap (m+1) n (n+1) (by omega) P hp]
  simp only [beta_apply]
  have hs :
      (∑ j∈range (n+1),(X*P).coeff j*Mpow m j)=
      (∑ j∈range n,(X*P).coeff (j+1)*Mpow m (j+1))+(X*P).coeff 0*Mpow m 0 :=
    Finset.sum_range_succ' (fun j=>(X*P).coeff j*Mpow m j) n
  rw [hs,coeff_X_mul_zero,zero_mul,add_zero,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_X_mul,←scalarComplement]
  ring

#print axioms modelUnary
#print axioms betaComplement
end ERKPhysical.BetaTables
