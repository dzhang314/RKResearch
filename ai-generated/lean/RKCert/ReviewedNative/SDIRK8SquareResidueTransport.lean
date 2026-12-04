module

public import RKCert.ReviewedNative.ScalarFibrePresentedSubring
public import RKCert.ReviewedNative.SDIRK8SquareOverCommutativeRing
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Transfer the local square determinant from a field to the whole
residue algebra, as soon as the diagonal, clocks, and original strict
entries have individually valid presentations. The quotient need not
be reduced, a domain, or a field. -/
namespace RKResearch.Certified.Graded.FiveCoordinate.Local
open ScalarFibreReduction
open scoped Matrix
variable {A K Q : Type*} [CommRing A] [CommRing K] [CommRing Q] {f : A→+*K} {q : A→+*Q}

theorem square_presentation {g : K} {z : Q} (N : Matrix (Fin 5) (Fin 5) K)
    (B : Matrix (Fin 5) (Fin 5) Q) (c : Fin 5→K) (C : Fin 5→Q)
    (gamma : Presented f q g z) (m : ∀i j,Presented f q (N i j) (B i j)) (clock : ∀i,Presented f q (c i) (C i)) :
    Presented f q (ringMatrix g N c).det (ringMatrix z B C).det:=by
  let R (v : Fin 5→K) (w : Fin 5→Q):=∀i,Presented f q (v i) (w i)
  let F (v : Fin 5→K):=N*ᵥv+g • v
  let U (v : Fin 5→Q):=B*ᵥv+z • v
  let X (v : Fin 5→K):=c*v
  let Y (v : Fin 5→Q):=C*v
  have n {v w} (h : R v w) : R (N*ᵥv) (B*ᵥw):=fun i=>
    Paired.sum (fun j=>N i j*v j) (fun j=>B i j*w j) (fun j=>(m i j).mul (h j))
  have full {v w} (h : R v w) : R (F v) (U w):=fun i=>(n h i).add (gamma.mul (h i))
  have mark {v w} (h : R v w) : R (X v) (Y w):=fun i=>(clock i).mul (h i)
  have one : R 1 1:=by
    intro i
    change Presented f q (1:K) (1:Q)
    simpa only [map_one] using Presented.of_source f q (1:A)
  have two : Presented f q (2:K) (2:Q):=by simpa using Paired.integer f q 2
  let I : Fin 4→Fin 5→K:=![1,X 1,X (X 1),N*ᵥ(N*ᵥ(1:Fin 5→K))]
  let J : Fin 4→Fin 5→Q:=![1,Y 1,Y (Y 1),B*ᵥ(B*ᵥ(1:Fin 5→Q))]
  have paid (k : Fin 4) : R (I k) (J k):=by
    fin_cases k
    · exact one
    · exact mark one
    · exact mark (mark one)
    · exact n (n one)
  apply Paired.det
  intro i j
  refine Fin.lastCases ?_ (fun k=>?_) j
  · have d:=Paired.sub (two.mul (full (mark one) i)) (mark (mark one) i)
    change Presented f q (((2:K)*F (X 1) i-X (X 1) i)^2) (((2:Q)*U (Y 1) i-Y (Y 1) i)^2)
    rw [pow_two,pow_two]
    exact d.mul d
  · simp only [ringMatrix,Matrix.of_apply,Fin.lastCases_castSucc]
    exact Paired.sub (Paired.sub (mark (full (paid k)) i) (full (mark (paid k)) i)) (full (full (paid k)) i)

end RKResearch.Certified.Graded.FiveCoordinate.Local
