# The real width-20 tight nonterminal rank edge is impossible

**Scoped theorem.** There is no ordinary real lower triangular 20-stage order-fourteen Runge--Kutta tableau with nonzero final weight, final clock different from one, and actual ordinary grade-six rank \(e_6=14\). This excludes the entire remaining singleton moving-cubic chart at that rank edge. It does not by itself rule out the other original width-20 rank windows.

In the last chart, the first three cubic ghost clocks are normalized to \(1,r,c\), with \(5r^2-22r+5=0\), \(c=5(1+r)/4\), and the first exterior is explicitly at clock \(c\) by the [exact fourth-row reduction](../dirk14-width-twenty-tight-fourth-moving-cubic-radau-reduction/README.md). We show that if the fourth cubic ghost is later than this exterior it must immediately follow it. The same fourth clock is then forced in either chronology, but a **necessary original residual is nonzero at that very clock**, where the intermediate rationally introduced norm denominator is zero.

## 1. At most one exterior can precede the fourth cubic ghost

Suppose the fourth cubic ghost follows the first exterior. Its predecessor among exterior rows is the explicit row at normalized clock \(c\). At every exterior row the genuine \(A\mathbf h\) and \(A(C\mathbf h)\) vanish, because they belong to \(F_4,F_5\subset K\). Before the fourth cubic ghost these two zero identities constrain the three taps into the first three cubic ghosts (at distinct clocks \(1,r,c\) and with distinct-position nonzero head entries). All actual first-column taps from the initial quadratic ghost are zero on exterior rows. The two marked identities have rank two on the three ghost columns, so their annihilator is a line. At the first exterior its ghost-tap vector is nonzero by its row sum and zero diagonal. Indeed all three ghost tap entries are nonzero: the two marked identities would force a vector supported on at most two of those three distinct labels to vanish.

Assume a second actual exterior also precedes the fourth cubic ghost. Its three ghost taps are a scalar multiple \(\lambda\) of those at the first exterior by the same rank-two identities. Its only additional predecessor is that one earlier exterior, at clock \(c\), with tap \(\mu\). Its own clock and diagonal are denoted \(T,\delta\). The genuine scalar primitive is exact through degree four at all exterior rows since \(F_5\subset K\). In the same homogeneous normalization as the preceding result, the first explicit exterior's ghost taps therefore integrate every such polynomial on \([0,c]\). Thus at the second exterior,

\[
       \lambda JP(c)+\mu P(c)+\delta P(T)=JP(T)
                          \qquad(\deg P\le4).                    \tag{1}
\]

Here \(JP(y)=\int_0^y P(X)\,dX\). There are three possible relative clock cases.

* If \(T\ne0,c\), divide the local clock normalization further by \(c\ne0\) and write \(z=T/c\). Test (1) on \((X-1)(X-z)\) and \(X(X-1)(X-z)\) in those rescaled coordinates, so both point terms vanish. Clearing only the ordinary integration denominators, the resulting equations are
  \[
     z^2(3-z)=\lambda(3z-1),\qquad
     z^3(4-2z)=\lambda(4z-2).
  \]
  Eliminate \(\lambda\) by cross multiplication. The exact difference is \(6z^2(z-1)^3=0\), contrary to \(z\ne0,1\). No division by a possible zero coefficient of \(\lambda\) is used.
* If \(T=0\), test (1) on \(X(X-c)\); the integral on \([0,c]\) is \(-c^3/6\ne0\), so \(\lambda=0\). Next \(P=X\) gives \(\mu=0\), and the row sum gives \(\delta=0\). All earlier taps and the diagonal then vanish. This is an actual zero row, contrary to the true \(L_7(0)\ne0\) pure relation there.
* If \(T=c\), all physical scalar inputs agree with the same three labels \(1,r,c\). The degree-two scalar Vandermonde identities for the two rows with target \(c\) give equal pooled coefficients at each label. In particular the label 1 has only its one cubic ghost in their respective prefixes, so equality there and the nonzero first tap force \(\lambda=1\). The actual vector \(A(C^2\mathbf h)\) has the same nonzero value at the two exterior rows: the additional exterior input carries zero \(\mathbf h\), and the nonzero three-tap vector cannot also annihilate \(C^2\mathbf h\) by the three-label Vandermonde. But \(A(C^2\mathbf h)\in F_6\), whose exact exterior trace is \(\mathbf w\mathcal P_1(C)\). At their common clock this forces the two original \(w\)-values to coincide, because the common marked value is nonzero. This contradicts the [full ordinary outside mesh](../dirk14-width-twenty-tight-quadratic-five-ghost-mesh/README.md): two distinct actual exterior rows at a common clock must have different \(w\)-values by the full \(E_{12}\) decomposition.

This proves that exactly one exterior occurs before the fourth cubic ghost in the non-ghost-first chronology. The first four physical rows are already ghosts; that exterior and the fourth cubic ghost are therefore adjacent physical rows 5 and 6. The timing proof does not require a generic exterior head, a nonzero fourth-column multiplier, or any assumption about later exterior clock repeats.

## 2. The one-interposed fourth clock

All four cubic ghost clocks remain distinct. Use the notation \(D,N,S,H_3,R_1,R_2\) of the [exact fourth-row result](../dirk14-width-twenty-tight-fourth-moving-cubic-radau-reduction/README.md#1-the-true-fourth-row-equations); \(S\ne0\) is the fourth actual head ratio. The singular third is already earned. Let \(a\) be the normalized actual fourth cubic ghost's tap to the interposed exterior. The latter has clock \(c\), the same as the third cubic ghost, but has zero pure head. It is essential to distinguish its scalar input from its marked input.

The genuine scalar hull \(V_4=(X-1)(X-r)(X-c)(X-d)\) still gives \(DS=N\), since the added scalar input vanishes at \(c\). For the two marked tests the interpolant \(H_3\) has value \(H_3(c)\ne0\) on this exterior's scalar input, even though the actual head is zero there. The genuine equations now read

\[
                R_1=aH_3(c),\qquad R_2=acH_3(c).                \tag{2}
\]

These are the actual fourth-row equations with this one extra input; all earlier equations defining their scalar and marked polynomials are still exactly those of the unchanged first three cubic ghost rows.

The exact scalar hull coefficients are the same as in the pinned proof. In particular \(D=0\) would give \(N=0\), forcing \(d=c\) (excluded), and \(D\ne0\) gives \(S=N/D\), hence \(d\ne0\). Eliminate only the interposed tap using \(R_2-cR_1=0\). Substitute the genuine value \(S=N/D\). The quotient-field reduction modulo \(P_5=5r^2-22r+5\) of this residual has denominator \(3(9d^2-24d+10)^2\) and numerator

\[
        -d^2(d-1)(135r-549)
                 (d-c)^3(d-r)\left(d-\frac{27-5r}{12}\right)^2
                     \pmod {P_5}.
\]

This is a necessary numerator relation by the exact cross multiplication with the original residual's nonzero denominators, **not** an inversion of the new displayed denominator. In particular that new denominator genuinely vanishes at the remaining value below. The exact leading factor \(135r-549\) is coprime to \(P_5\). All distinct-clock guards and \(d\ne0\) thus force

\[
                                      d=\frac{27-5r}{12}.
\]

## 3. The true residual at the surviving norm root contradicts both placements

The preceding all-four-prior proof also forces exactly the same candidate \(d=(27-5r)/12\). However, at this candidate the denominator introduced by the intermediate polynomial quotient-field reduction is zero. The two reduced numerator relations by themselves only yield a necessary clock. One must evaluate the **original** residual, which is well-defined.

In both actual placements, the original scalar hull fraction \(S=N/D\) uses the same \(D\ne0\), since the additional input in the interposed case is at a hull root. At the candidate \(d\), the actual specialization gives

\[
      D=\frac{4(4r-1)}5\ne0,\qquad
      S=-\frac{4(65r-311)}{729}.
\]

The nonzero guard follows either from the original hull proof or from the exact coprimality of \(4r-1\) with \(P_5\). The original interpolation \(H_3\) also has an earned nonzero denominator \(V_3(d)\). Substitute these actual values into the original \(R_1,R_2\) **before** any rational reduction in the clock \(d\). The exact two values modulo \(P_5\) are

\[
       R_1=-\frac{25(15r+13)}{6561},\qquad
       R_2=-\frac{5(3205r-13707)}{39366}.
\]

Thus if all four cubic ghosts precede the first exterior, the necessary original \(R_1=0\) is false: \(15r+13\) is coprime to \(P_5\).

In the one-interposed case, equation (2) still requires \(R_2-cR_1=0\). Substituting the displayed true residues gives instead

\[
                      R_2-cR_1=\frac{160(5r+213)}{19683}\ne0,
\]

since \(5r+213\) is also coprime to \(P_5\). This rules out the remaining interposed case without assuming its interposed tap is zero or discarding any genuine input.

These checks are direct specialization of the original equations (the replay cross-audits even the rational reductions after specialization). They introduce no inverse of the vanishing norm \(9d^2-24d+10\).

## 4. Dispatch of the entire tight nonterminal rank edge

The [five-ghost reduction and mesh](../dirk14-width-twenty-tight-quadratic-five-ghost-mesh/README.md) reduce the original width-20 nonterminal \(e_6=14\) edge to an actual quadratic pure defect supported at one, two, or five numerical ghost clocks. The defect is nonzero (its first physical row is a literal ghost with nonzero clock), and the ghost count, true pure ranks and scalar mesh are all inherited for this very rank edge.

The [five-distinct-clock exclusion](../dirk14-width-twenty-tight-five-distinct-quadratic-ghosts-exclusion/README.md) rules out five. The [invariant cubic exclusion](../dirk14-width-twenty-tight-five-ghost-invariant-cubic-exclusion/README.md) rules out two, since then the rank-two \(F_3=\mathbf g\mathcal P_1(C)\) is invariant; it also rules out an invariant \(F_3\) with one quadratic clock. Hence the remaining original case has precisely the singleton quadratic support and noninvariant \(F_3\) considered in §§1–3.

The pinned singleton and third/fourth reductions force the actual first-row chronology and singular third described above. There are at least three preceding cubic ghosts. The two possible relative positions of the fourth ghost and first exterior are both impossible by §3, with §1 ruling out multiple intervening exterior rows. Thus every allowed support count and chronology at the original tight nonterminal rank edge is excluded.

No statement is made here about the terminal \(c_s=1\) edge, lower rank \(e_6\), or an unrestricted width-20 contradiction. Real DIRK14's global minimum is not changed by this scoped theorem alone.

## Replay

Both modes check the exact chronological integral minor, singular fourth residual factorization with the original denominator's cross identity, and the original specialized nonzero residuals at the introduced norm root. The exact input pins include the previous support alternatives and fourth-row reduction. The theorem is mathematical with exact arithmetic replay, not a claim of new Lean-native verification.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
