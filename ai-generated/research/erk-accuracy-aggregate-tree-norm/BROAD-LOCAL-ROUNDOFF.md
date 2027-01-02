# Separating tableau arithmetic from final-state addition

The preceding [fixed-step endpoint panel](BROAD-PATH-STORAGE.md) found that none of the tableau arithmetic scores reliably ranked accumulated arithmetic error. The following controlled experiment distinguishes the error in **computing the RK increment** from the rounding of the final addition to the state. It uses the same 20 tableaux, 24 formulations, 14 domains, four precisions, eight successive time points and archived step sizes, without choosing methods or models based on their earlier results.

At each point on the high-precision intended trajectory, round the state to the selected format. Let \(\mathbf y_q\) be this common state. Compute the increment \(\widehat{\boldsymbol\Delta}\) using the stored tableau with ordinary serial MPFR arithmetic at the selected precision, and let \(\boldsymbol\Delta\) be the increment using precisely the same input state and stored tableau at 320 bits. Write \(\operatorname{RN}\) for rounding at the selected precision. Then the full one-step error decomposes as
\[
 \operatorname{RN}(\mathbf y_q+\widehat{\boldsymbol\Delta})-
          (\mathbf y_q+\boldsymbol\Delta)
 =
 (\widehat{\boldsymbol\Delta}-\boldsymbol\Delta)
 +[\operatorname{RN}(\mathbf y_q+\widehat{\boldsymbol\Delta})
            -\mathbf y_q-\widehat{\boldsymbol\Delta}] .
\]
The two terms are the increment-arithmetic error and the state-addition error. This is an identity of signed vectors; their norms need not add.

For an additional diagnostic, retain the identical native stage values but form the output dot product as an exact rational sum of dyadic products, round this sum once, and multiply by the step size in the selected format. Call the resulting increment \(\widehat{\boldsymbol\Delta}_{\rm dot}\). This is an oracle for an accurately accumulated dot product, not a performance claim, and it does not remove all errors in forming the increment.

The data contain RMS errors over all components and eight local evaluations, in units of roundoff. There are 1,920 RMS comparisons (15,360 individual local evaluations) rather than new independent ODE types.

## Results

Final-state addition error is greater than increment-arithmetic error in **1,908 of 1,920** RMS comparisons. Median ratios of addition to increment error are 6.74, 6.21 and 3.99 at orders 5, 10 and 12. Thus the poor arithmetic ranking in the endpoint experiment is not evidence that the tableau is irrelevant to the arithmetic of the increment; the state update introduces a largely independent contribution.

| Order | K0 rank, ordinary increment | K0 no-fit skill, ordinary increment | Stage-energy rank, exact-dot increment | Stage-energy no-fit skill, exact-dot increment |
|---:|---:|---:|---:|---:|
| 5 | .769 | .602 | .813 | .730 |
| 10 | .788 | .493 | .781 | .608 |
| 12 | .592 | .239 | .897 | .672 |

Ranks are domain-balanced cross-family pairwise concordances; no-fit skill is the pooled \(1-\sum(\log(e_i/e_j)-\log(s_i/s_j))^2/\sum\log(e_i/e_j)^2\) on strictly positive pairs. No regression is fitted. The stage-energy score here is the square root of the previously archived stage-energy term, i.e. the Euclidean norm of the output weights on stages with nonzero rows. It is not an operator norm of a Jacobian. The previous K0 score includes output, stage and storage-energy terms. The maximum paid absolute path amplification still gives negative no-fit skill at every tested order, even on the increment alone.

The exact-dot oracle improves RMS increment error in 812/960, 631/672 and 276/288 comparisons; the median exact-dot/ordinary error ratios are .828, .647 and .513. It is not a universal monotonic improvement, because changing one arithmetic error can remove its cancellation with another. In particular this does not guarantee an improved final state when the state-addition error dominates.

These results distinguish a legitimate local arithmetic diagnostic from a full-trajectory prediction. They support the existing simple energy proxies for increment arithmetic, especially when output accumulation is controlled, but do not justify advertising them as universal endpoint-accuracy measures. The order-12 evidence still uses only three constructors. The reference states and stage evaluations are not experiments with independently randomized rounding: deterministic rounding phases and problem scales remain important.

Reproduce using `python broad_local_roundoff.py`. It shares the direct Butcher stepper with the preceding panel; extracting that stepper reproduced all 1,920 prior rows and scores exactly, with the original compressed result unchanged. All values are in `broad-local-roundoff.json.gz`.
