# The saturated visible, anchored DIRK14 case is impossible

**Theorem.** No real lower triangular Runge–Kutta tableau with 20 stages
and order at least 14 satisfies all of the following conditions on the
original tableau.

1. The dimensions of the spans of its Butcher weight vectors at grades
   6 through 11 are \((13,15,17,18,19,20)\), the \(M_6\) rank case.
   Grade \(j\) includes trees with at most \(j+1\) vertices.
2. The reverse invariant space \(U_r\) has dimension one. Its escaping
   generator has a nonzero sum at some abscissa, and the reflected cubic
   defect is not in \(U_r\).
3. The forward invariant space \(U_f\) has dimension three and is contained
   in the grade-four pure defect space \(F_4\). The fourth-grade defect
   profile on the signed stages is nonzero.
4. An actual stage at abscissa zero has the exact zero-abscissa model
   through grade eight.

The invariant spaces, signed generator, and defect profile are those of
the [original rank and profile reduction][anchored], not of a smaller
tableau. The theorem allows signed or zero weights, repeated abscissae,
and zero diagonal entries. It neither excludes the unsaturated
\(\dim U_f=2\) case nor changes the real DIRK14 stage interval, **20–21**.

## Proof

**First reduce to one scalar obstruction.** The [anchored bands][anchored]
give a clean stage with proper abscissa \(r\), an exceptional abscissa
\(\tau\), and the same scalar quartic profile in all three alternatives:
\[
 P(X)\coloneqq \kappa\frac{D(X)}{(X-r)(X-\tau)},\qquad
 D\coloneqq L_7'/56,\qquad \kappa\ne0 ,
 \tag{1}
\]
where \(L_7\) is the shifted Legendre polynomial normalized at one.
Use all the physical stages up to and including the clean stage. Find
a relation with a scalar polynomial \(R\) in this initial segment,
correct it by a genuine vector of \(U_f\), then apply the triangular
matrix. The corrected vector and its image both vanish on the segment.
At five earlier signed abscissae the resulting polynomial identity is
impossible by root multiplicities. At six or seven it forces a
quadratic-over-affine relation on five fixed cardinal primitive ratios.
One \(5\times5\) determinant excludes both positions. Here and below
“earlier” means physical index, not numerical abscissa.

**Cover the weighted alternatives.** The [silent-core reduction][silent]
first removes an identically silent exceptional head. The [weighted
distribution theorem][weighted] then gives exactly the following cases.

| Weights at the exceptional abscissa | Conclusion |
| --- | --- |
| Three distinct, nonstandard weighted amplitudes | [The hard-case proof](proof.md) uses the original first-clean window and excludes each of its three positions. |
| Standard amplitudes and nonzero coupling \(T(\tau)\) | [The nonzero-coupling proof](standard-nonzero.md) retains one linear functional on all the earlier unweighted exceptional coordinates. It derives the needed stage window without transferring the hard case's chronology. |
| Standard amplitudes and zero coupling \(T(\tau)\) | The [grade-eight theorem][grade-eight] excludes a single supported unweighted reverse entry. [The zero-coupling proof](standard-zero.md) uses two actual cardinals to show that the earlier exceptional trace has dimension one modulo \(U_f\), and applies the same scalar obstruction. |

The two standard proofs lift an actual vector in the kernel on the
initial segment before using \(A\). Neither requires \(A\) to act on
quotient classes, and neither divides by the projection of the scalar
unit. In grade eight the term supported at \(\tau\) is discarded only on
the four other sampled abscissae. These alternatives exhaust the stated
hypotheses. \(\square\)

## Evidence and replay

The base revision is recorded in [SOURCE-REVISION](SOURCE-REVISION).
[PINNED.tsv](PINNED.tsv) pins the direct mathematical input bundles.
[Source map](SCOPE.md) identifies which intermediate results and
historical certificates are not replaced. This is a written deduction,
supported by a small exact arithmetic replay, **not** a Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
python3 check.py
~~~

The determinant is \(486\bmod1361\); integration denominators and the
needed cardinal values are units there. The chosen collecting residue
covers all real \(r\) by irreducibility of \(D\) and transitivity on
single roots. To verify the input manifests, use the repository's
versioned verifier with the source research directory at the pinned
revision (not an arbitrary later worktree):

~~~sh
RK_M5_INPUT_ROOTS=/path/to/pinned/ai-generated/research \
  python3 /path/to/pinned/ai-generated/tools/verify-inputs-v1.py .
~~~

[anchored]: ../dirk14-width-twenty-marked-full-eleven-m5-m6-one-reverse-core-live-visible-anchored/README.md
[silent]: ../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-visible-silent-core/README.md
[weighted]: ../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-weighted-tau-triple/README.md
[grade-eight]: ../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-tau-grade-eight-tail/README.md
