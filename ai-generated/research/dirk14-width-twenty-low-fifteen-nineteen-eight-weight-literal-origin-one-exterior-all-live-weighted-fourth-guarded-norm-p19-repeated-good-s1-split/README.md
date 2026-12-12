# Split the repeated-good residue support by the number of vanishing roles

Use only the real width-20 DIRK14 chart with
seven-pair ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\),
eight ordinary nonzero weights, literal weighted origin, one ordinarily
weighted exterior singleton, noninvariant \(F_6^0\), all three first proper
heads live, first physically weighted nonorigin raw at the fourth proper
debut, and all five exterior ghosts before the third proper raw.

The [analytic discriminant cancellation](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-discriminant70-division/README.md)
and [simple-good screen](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-crt-phase-b-screen-receipt/README.md)
leave residue support of mass 732 at 19. Our goal here is only to determine
which part can be screened later without splitting any septic or choosing
any diagonal. No factor is declared impossible in this replay.

## 1. Separate and reconstruct every power

Let \(n\) be the monic normalization of the verified degree-5520 residue
polynomial \(\overline{\mathcal N_\star}\). Let \(C\) and \(d\) be the
monic parameter-polynomial normalizations of the reduced zero-clock factor
\(C_0\) and of the reduced discriminant of the monic hull, respectively.
Here \(C\) has degree 1 and \(d\) has degree 12. The analytic cancellation
has already removed every coalescent factor, so \(\gcd(n,d)=1\). The census
identified the repeated-good factors with multiplicity six, with distinct
degrees \(1,1,11,12,95\), and the single zero-clock factor \(C\) with
multiplicity 12. The source does not split these factors.

Check \(\gcd(n,C^{13})=C^{12}\) before the exact quotient
\(q=n/C^{12}\). With \(e=\gcd(q,q')\), define
\begin{equation}
       H\coloneqq e/\gcd(e,e'),\qquad
       G\coloneqq q/H^6 .
\end{equation}
Validate both exact divisions, \(\deg e=600,\deg H=120,\deg G=4788\),
squarefreeness of \(H,G\), their coprimality and \(e=H^5\).
The \(H^5\) identity is checked rather than assumed from a derivative
when a multiplicity could be divisible by 19. This proves exactly
\(n=C^{12}GH^6\), with both good pieces coprime to \(C d\).
Compare the exact coefficient digests of \(G\), of \(d^{70}n\)
(the old monic degree-6360 polynomial), and of \(d^{70}C^{12}H^6\)
(the old untouched monic degree-1572 complement). These checks join
the same subset to the published simple-good screen. The \(C^{12}\)
factor is retained **separately** in full, even though other work
treats prime-field residues. The arithmetic below does not apply
that theorem or drop the two repeated-good linear factors.

## 2. One weighted sum detects exactly one vanishing role

At any root \(t\) of \(H\), the residue hull is monic with seven
distinct nonzero roots over an algebraic closure. Index the 420
roles by their ordered fourth and third clock and unordered pair
of first clocks. With \(q_i=R_i/B_{\sharp,i}\) from the
[verified five-coordinate bank](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-weighted-coordinate-reconstruction-receipt/README.md),
we have
\begin{equation}
  S_1=\sum_i\prod_{j\ne i}q_j,\qquad
  \overline{\mathcal N_\sharp}=\prod_iq_i .
\end{equation}
The identity is the bank's defining symmetric polynomial identity,
not an interpolation claim made in this replay. The bank uses
\(B_\sharp\), not the newer \(B_\star\). The two role quotients
differ by a **unit on this residue hull**, so their vanishing-role
sets agree. Because \(t\) is a norm root, at least one role vanishes.
If exactly one vanishes, precisely its one summand remains in
\(S_1(t)\), a product of nonzero factors; if at least two vanish,
each summand contains a zero factor. This argument is independent
of whether the unique role has a multiple root as a function of \(T\);
there is no cancellation alternative in the unique-role case.

Thus make only the ground-polynomial split
\begin{equation}
      H_{\mathrm{many}}\coloneqq \gcd(H,S_1),\qquad
      H_{\mathrm{one}}\coloneqq H/H_{\mathrm{many}} .
\end{equation}
The first factor consists exactly of parameters with at least two
vanishing roles; the second consists exactly of parameters with one.
Take \(S_1\) modulo \(H\) first. Check it is zero modulo
\(H_{\mathrm{many}}\), and verify a Bézout unit relation modulo
\(H_{\mathrm{one}}\) when this modulus is nonconstant.
Check exact recombination
\[
    n=G\,C^{12} H_{\mathrm{one}}^6 H_{\mathrm{many}}^6 .
\]
All multiplicities are kept. Either piece may be constant 1.
No reduced diagonal guard, affine point, or infinity point is excluded.

## 3. Smallest separate first check

Required inputs are three exact endpoint manifests (division, prior
screen receipt, reconstructed bank). The script uses only the literal
verified \(S_1\) array from the bank, no other weights. All arithmetic
is in \(\mathbb F_{19}[T]\) with degree at most 6360, a single process
and a hard 12-second cap. There is no factorization, no Frobenius
grid, no hull extension, no role or diagonal test, and no division
by any guard. Output both new arrays, their digests, degrees and
mass without changing the coefficient-domain or stage bound.

Coordinate ratios on \(H_{\mathrm{one}}\), the all-projective
rank test, and the derivative/valuative path on
\(H_{\mathrm{many}}\) are separately gated plans in
[FOLLOW-ON.md](FOLLOW-ON.md), not commands in this packet.

~~~sh
sha256sum -c SHA256SUMS
bash split.sh
~~~
