module

public import RKCert.ReviewedNative.Chronological.ComplementaryTwoSlackPath
public import RKCert.ReviewedNative.ComplementarySchurActual

public section

/-! # Two fixed complementary word paths at order 256 -/

namespace RKResearch.Certified.Graded

open Chronological Module

private def zeroPath : List DirkTwoSlackMove :=
  (List.replicate 11 [.front,.front,.pair]).flatten ++ [.front,.front] ++
    List.replicate 28 .pair ++ [.rear,.pair] ++ (List.replicate 9 [.rear,.rear,.pair]).flatten ++
    [.rear,.rear,.rear,.pair,.rear,.rear,.pair]

private def squarePath : List DirkTwoSlackMove :=
  List.replicate 6 .front ++ [.rearTwo,.pair] ++ (List.replicate 4 [.front,.front,.pair]).flatten ++
    [.front,.front] ++ List.replicate 43 .pair ++ [.rear,.pair] ++
    (List.replicate 4 [.rear,.rear,.pair]).flatten ++ [.rear,.rear,.rear,.pair] ++
    List.replicate 4 .rear ++ [.frontTwo]

set_option maxRecDepth 4096 in
private theorem zero_path_credit : complementaryTwoSlackPathCredit 256 78 78 zeroPath 2 127=some 3687 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem square_path_credit : complementaryTwoSlackPathCredit 256 39 42 squarePath 2 127=some 5628 := by
  decide +kernel

variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- DIRK word order 256 with at most 78 zero diagonals requires 3,816
stages over a field. No endpoint or effective link is assumed. -/
theorem HasACWordOrder.dirk_order256_stages_of_zero_diagonal_cap
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (zeros : (zeroDiagonalSites A Finset.univ).card ≤ 78) : 3816 ≤ s :=
  ho.dirk_stages_of_zero_sites_two_slack_path ha (by decide) zeros zero_path_credit

/-- An actual kernel debit of 39 and square-cut debit of 42 are
sufficient for the stronger fixed word-order-256 path. -/
theorem HasACWordOrder.dirk_order256_stages_of_square_kernel_budgets
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (kernel : finrank K (volterra A).ker ≤ 39) (budget : ∀ t ≤ s, s ≤ 42+volterraCutSquareRank A t) : 5757 ≤ s :=
  ho.dirk_stages_of_square_two_slack_path ha (by decide) kernel budget square_path_credit

/-- With at most 78 zero diagonals, 39 effective links and 38
consecutive two-link sources meet the stronger path's actual rank
budgets. Adjacency is in the filtered zero order, not physical order. -/
theorem HasACWordOrder.dirk_order256_stages_of_effective_zero_links
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular) :
    let M := Matrix.diagonal (nodes A)*A-A*Matrix.diagonal (nodes A)-A*A
    ∀ {n : ℕ} (e : Fin n ≃o SchurZero M) (links pairs : Finset (Fin n)),
    (∀ i ∈ links, ∃ j : Fin n, j.val=i.val+1 ∧ effectiveZeroSchurLink M (e i) (e j)≠0) →
    (∀ i ∈ pairs, i∈links ∧ ∃ j∈links, j.val=i.val+1) →
    (zeroDiagonalSites A Finset.univ).card ≤ 78 → 39 ≤ links.card → 38 ≤ pairs.card → 5757 ≤ s := by
  intro M n e links pairs first second cap edges chains
  obtain ⟨square,kernel⟩ := volterra_effective_zero_links_39_42 A ha e links pairs first second cap edges chains
  exact ho.dirk_order256_stages_of_square_kernel_budgets ha kernel square

end RKResearch.Certified.Graded
