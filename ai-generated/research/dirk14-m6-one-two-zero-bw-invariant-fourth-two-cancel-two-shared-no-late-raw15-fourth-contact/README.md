# Real DIRK14 M6 (1,2): the fourth genuine reverse contact excludes 156 stage-15 ghost placements

**Exact scope.** Use precisely the original real width-19
order-14 M6 \((1,2)\) invariant-fourth zero-pool chart and
zero-weight physical raw 15 of the
[symmetric cubic locus](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-raw15-cubic-locus/README.md),
including both cancellation geometries, their actual mismatch
premises, distinct \(\theta\), and no-late third cut. The actual
reflected ghost clock \(z\) lies in one of its 22 nongrid
algebraic brackets. In the true reverse order the first
nonzero ordinary labels are \(a,b,c\), then the ghost, then
a fourth true proper ordinary row \(r\). These names describe
physical order, not numerical increasing order. There is
no later ordinary or signed comparison hidden in the proof.

The 22 clock brackets, the six orders of each associated
proper triple, and the three possible remaining labels
for \(r\) give 396 placements. The next contact rules out
156; the other 240 have exactly two distinct nonzero real
roots of **this necessary scalar equation**, not verified
prefix tableaux or solutions to any other contacts.
In particular the two estimated reflected clock brackets
above one are now excluded by this fourth-row test.
The extra ordinarily weighted raw and all no-late guard
failures remain outside this proof. No unrestricted bound changes.

## 1. Division-free linear scale recovery on the two original cubics

Take the same homogeneous first-proper normalization \(a=1\)
as in the cited locus. Write \(P=\sum_{i=0}^3 p_i X^i\),
\(Q=\sum_{i=0}^3 q_i X^i\) for the original rational-coefficient
cubics, padded with zeros as necessary, with \(X=D_b\).
Use the unscaled rational cubics of the original raw-15
two-cubic source; their solutions agree with the integral
cubics in the parent because the original denominators
and removed alias factors are nonzero. Set
\[
 R_2=q_3P-p_3Q=A_2 X^2+B_2 X+C_2,\qquad
 k=q_2 A_2-q_3 B_2 .
\]
Then the exact polynomial combination
\[
 A_2^2Q-(q_3A_2X+k)R_2=S_1X+S_0
\]
has
\[
 S_1=A_2^2q_1-q_3 A_2 C_2-k B_2,\qquad
 S_0=A_2^2q_0-k C_2 .
\]
These follow by cancelling the coefficients of \(X^3,X^2\)
before evaluation, with no division by \(p_3\) or \(A_2\).
Thus every real actual common \(X\) obeys this linear test,
also in a specialized lower-degree fibre.

The exact boxes enclose \(q_3,S_1\) away from zero at all
132 ordered clock placements. They use the nonzero \(S_1\)
to enclose \(X=-S_0/S_1\), and separately check nonvanishing
of \(X,C_*,D\) and \(D_c=-C_*X/D\) there in the parent notation.
The latter guards allow every later normalized measured
row read. Enclosing zero at this candidate in the two
original cubics is a consistency check, never a proof of
equality from intervals.

## 2. The actual fourth row gives a genuine quadratic, with no ghost donor

Let \(D_t=d^\sharp_{i_t}/v_{i_t}\) on the actual proper
weighted rows. Before \(r\), the chronological reverse
prefix consists exactly of the literal terminal at zero,
the three proper rows \(a,b,c\), and the zero-ordinary-weight
ghost at \(z\). The literal terminal has \(d^\sharp=0\)
by its first reverse position and the true definition
\(d^\sharp=N(vY^2)-vY^3/3\). Write \(U=D_r\).
The four true scalar discrepancy tests determine the
four normalized actual proper-to-row taps \(T_t(U)\),
\(t=a,b,c,r\), by
\[
\begin{split}
 \sum tT_t &=r^2/2,\\
 \sum t^2 T_t&=r^3/3+U,\\
 \sum t^3 T_t&=r^4/4+U L_4(r),\\
 \sum t^4 T_t&=r^5/5+U L_5(r).
\end{split}
\]
The existing ghost does not contribute because its original
ordinary weight is zero; the terminal does not contribute
at these positive degrees. The nonzero distinct proper
labels make the moment matrix nonsingular, by factoring
one clock from each column of its usual Vandermonde
matrix. Hence \(T_t=T_t^0+U T_t^1\) with no dependency on
an unknown ghost tap. Here \(L_4\) is determined at \(a,b\),
and \(L_5\) from the original \(L_5-(a+b+c)L_4+(ab+ac+bc)\)
quadratic at \(a,b,c\) with measured values
\(\xi_t/D_t\). Those samples are not new consistency reads.

Now use the same genuine signed comparison
\(N((Y-z)d^\sharp)=d^\sharp K_2(Y)\) with \(K_2\in P_2\)
that paid the preceding ghost equation. Its values at
the first three actual proper weighted rows determine it
as a polynomial. At \(r\) the real ghost **donor** is killed
by \(Y-z\), not by a conjectured zero matrix tap. The
actual weighted comparison at this new physical row yields
\[
 \sum_{t=a,b,c} T_t(U) D_t(t-z)
       +T_r(U)U(r-z)-U K_2(r)=0.
\]
No division by \(U\) occurs, so even \(D_r=0\) would have
to satisfy it. The leading and constant coefficients of
this real quadratic are nonzero at all 396 placements.
Its discriminant is strictly negative at 156, immediately
excluding those actual chronological choices, and strictly
positive at 240. In the latter cases the two distinct
conditional scalar roots are real and both nonzero.
This does not ensure the true diagonal/ghost tap, further
adjoints, or remaining original RHS equations can be met.

## 3. Exact enclosure and independent directed replay

The six fixed-root brackets and all 22 parent clock
brackets are bisected using directed rational Horner
signs; a box is kept only with exact opposite endpoint
signs. Parent isolation supplies uniqueness of the
specified root. Results are enclosed on an integer grid
of spacing \(10^{-78}\); additions, multiplications,
reciprocals and divisions round downward/upward by their
actual endpoint bounds, and every division requires a
nonzero divisor interval. Real signs are asserted only
where the *entire* rational enclosure has that sign.
There is no reduction modulo a prime and no approximate
lift or omission of an infinite-leading/zero solution.

Standard mode computes the moment taps with the
weighted Lagrange cardinal coefficients. Direct mode
independently solves the original scalar moment systems
at the third and fourth actual rows by guarded Gaussian
elimination with directed arithmetic; for the extra
quadratic it directly measures the fourth residual at
\(U=0,+1,-1\), reconstructs its coefficients from those
three values, and uses rational endpoint division.
Both reproduce every bracket's negative/positive count,
including the two 18-out-of-18 exclusions above one.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The leaf uses only Python's standard library. Both modes
verify and replay the pinned parent, whose standard mode
uses SymPy and python-flint. No compiler is used.
