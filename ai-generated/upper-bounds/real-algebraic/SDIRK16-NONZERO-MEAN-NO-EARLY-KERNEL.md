# The nonzero-mean SDIRK10 case with neither endpoint old

**Result.** In the stated real, ordinary order-10, width-16 fixed-head causal physical chart, the mean cubic defect cannot be nonzero if the length-three zero-model space has trivial mean kernel and neither of the last two live clocks is among the three old labels. The chart includes the protected seven-row head, exact size-five feed, protected weighted-adjoint identities, three distinct old rows followed by six fresh representatives, and nonzero pooled masses and shares. This result does not exclude an old endpoint, an early mean kernel, or an unrestricted 16-stage tableau.

## Why only two old families need checking

Use the notation of the [complementary case](SDIRK16-COMPLEMENTARY-OLD-PAIR.md): \(X\) marks the live clock, \(M\) takes the mean, \(L\) is the causal adjoint, and the old labels are \(1,a,b\). The four marked moments put the means of the length-three zero-model space in \((M\mathbf g)\mathcal P_1\). Triviality of its mean kernel and the independent \(\mathbf g,X\mathbf g\) give
\[
 W_3=\operatorname{span}\{\mathbf g,X\mathbf g\}.
\]
In particular \(g_2\ne0\): at the second old row, \(L\mathbf g\) has value \(g_2+(a-1)/2\), but if \(g_2=0\) both spanning vectors vanish there. Writing \(s=g_2\), the same first two reads give \(L\mathbf g=(1+(X-1)/(2s))\mathbf g\). The third-old-row identity \(3\mathbf d=2(L\mathbf g+X\mathbf g)\) forces \(2(a-1)t(2a-1-b)=0\), with \(t\) the second old tap of that row. At \(t=0\) the first identity gives \(g_3=s\), hence \(b=4-a\) by distinctness; otherwise \(b=2a-1\).

## Coverage

* The [complementary proof](SDIRK16-COMPLEMENTARY-OLD-PAIR.md) covers \(b=4-a,\ t=0\), including all possible numbers of masks.
* In the affine case \(b=2a-1\), the shared weighted mean map rules out at least two masks, and the [affine first reduction](SDIRK16-AFFINE-OLD-PAIR.md) excludes one. With no mask, a first old clock forces its correction factor to vanish. The [zero third component](SDIRK16-AFFINE-ZERO-THIRD.md) and [other exceptional frames](SDIRK16-AFFINE-EXCEPTIONAL-FRAMES.md) exhaust the guard failures. In the remaining generic case the fresh clock is first, and the second live clock is one of \(1,a,b\). The [second-clock-one proof](SDIRK16-AFFINE-SECOND-ONE.md) handles 1; the proof below handles the other two.
* The [old-terminal off-mask result](SDIRK16-OLD-TERMINAL-OFF-MASK.md) is separate. It requires one mask off both endpoints and is not used here.

All exact reductions below were independently audited. The unrestricted real strict SDIRK10 interval remains **15–17**.

## Completion of the affine generic no-mask chart

Keep the real fixed-head causal physical width-16 chart with
ordinary order ten, \(M\mathbf g\ne0\), \(g_2\ne0\), no
length-three mean kernel, and both endpoints outside the old
labels. The affine old family has \(b=2a-1\).
The mask and exceptional affine packets handle all its
nongeneric fibers; the previous generic packet excludes
second live label \(1\). Here exclude the two remaining generic
second-label choices \(a,b\). In combination with the
complementary proof, this excludes precisely the no-early-kernel,
nonzero-mean chart just specified. It is not an unrestricted
width-16 exclusion.

### Reuse of the two cubic gates

Use the affine-old-pair companion and the previous second-label
\(1\) proof with second old live label \(z=a\) or \(z=b\), and
third live label \(j\) equal to one of the other two old labels.
The first live label is \(w\). Put
\[
 S_2=a^2-4a+2,\quad D=a^3-7a^2+10a-2,\quad
 N_K=2DK,\quad N_C=3S_2DC,\quad
 \Gamma=(a-3)(a-2)^2(a-1)^3.
\]
Let \(P_5=a^5-14a^4+60a^3-90a^2+45a-6\) and
\(P_3=2a^3-14a^2+23a-9\). These are the \(C(a),C(b)\)
exception polynomials after removing the guarded factors.

The necessary moment-free clock cubics from the affine proof
are cleared by \(-12S_2D(4a^3-24a^2+39a-17)\) for \(z=a\),
and \(-12S_2(4a^3-24a^2+39a-17)\) for \(z=b\).
Their exact numerator rows \(H_z(a,w)\), ascending in \(w\),
are the integer table \(\mathrm{HC}\) in the replay. These
are obtained by the same old interpolation of
\(-J(XK)(i)/g_i\) and the explicit formula for \(K,C\).
The leading coefficient is nonzero on the chart by the
projection-bridge proof. Clearing the affine terminal
projection write \(R_i^h=E_0(w)^2 R_T(i)\).

For \(t=V_w/Q(w)=\gamma/C(w)\), use the old-null input with mean
\((X-z)V-(w-z)t E Q\) and model \(f=(X-z)K-(w-z)tQ\).
It vanishes at the first two live labels, has length at most
three, and its primitive is paid through length four.
Comparing the primitive with the input at \(z,j\) gives the
same determinant as in the second-label-\(1\) proof:
\[
 F_j=L_jR_z^h-L_zR_j^h,\qquad
 L_i=N_C(w)\bigl(J(XN_K)(i)-z JN_K(i)-(i-z)N_K(i)\bigr)
                           -2(w-z)\Gamma JQ(i).
\]
The clearing factor is \(6S_2 D^2 C(w)E_0(w)^2\), all guarded.
If \(j=1\), the two products in \(F_j\) have degree bounds
\(9+8\) and \(12+4\) in \(a\); otherwise the bound is
\(12+8\). Both gates have degree at most three in \(w\).
The \(a\)-degrees of \(H_a,H_b\) are at most ten and seven.
Thus the padded cubic resultants have degrees at most
\(81,90\) for \(z=a\) and \(72,81\) for \(z=b\),
first the orientation \(j=1\), then the other orientation.

### Guard factors and a sharper sealed enclosure

The exact guard divisors of those resultants are
\[
 (a-1)^6(a-2)^3(a-3)P_5\quad(z=a),\qquad
 (a-1)^6(a-2)^2(a-3)D^3P_3\quad(z=b).
\]
Here is the polynomial justification. Write
\(F_j=N_C(w)U_j-2(w-z)\Gamma W_j\), with
\(W_j=JQ(j)R_z^h-JQ(z)R_j^h\).
Both \(U_j,W_j\) vanish modulo \(a-1\), since the old
labels coincide at \(a=1\). Thus \(F_j\) has factor \(a-1\),
paying \((a-1)^3\) in the padded resultant.

For \(z=b\) the polynomial \(F_j\) is also divisible by
\(D\). Modulo \(D\), \(N_K=\beta(X-1)(X-a)\) with
\(\beta=-2(3a-5)\) a unit. The identity \(JK+cK=\gamma Q\)
implies \(N_CN_K=2\Gamma Q\) there, so
\(N_C(w)=2\Gamma(w-b)/\beta\). Then
\(J(XN_K)-b JN_K=\beta JQ\), and
\((i-b)N_K(i)=0\) on the old labels. This cancels the
two terms of each \(L_i\), proving the \(D^3\) factor.

After taking those scalar factors from \(F_j\), let
\(\omega=-N_C(0)/N_C'\). The derivative \(N_C'\) is a unit
at \(a=1,2,3\). At \(\omega\) the first term of \(F_j\)
vanishes. The factor \(\Gamma\) gives orders \(3,2,1\)
at \(1,2,3\) even after \(a-1\) is removed because
\(W_j/(a-1)\) is a polynomial. For \(z=a\), at \(a=2\)
there is one extra order from
\(\omega-a=-N_C(a)/N_C'\), as \(N_C(a)=-(a-2)P_5\).
The exact integer check verifies that \(H_z(a,\omega)\),
after clearing \((N_C')^3\), has these same factors.
Moreover \(H_z(a,z)\) and \(N_C(z)\) are zero modulo
\(P_5\) or \(P_3\) respectively, so \(w=z\) is a common
root modulo that polynomial. The other divided factors
are coprime to it: for \(P_3\) use \(P_3=2D+3a-5\),
\(D(5/3)=-4/27\), and the values at \(1,2,3\); for \(P_5\)
the values at \(1,2,3\) suffice. The common-root
argument modulo each power uses the same evaluation
column in the Sylvester determinant as in the previous
proof. This establishes the two displayed exact divisors,
not a near-zero numerical inference.

The degree bounds of the four quotients are consequently
\(66,75,51,60\). The original archived isolating box is
not fine enough for robust interval recovery here.
Reuse its exact preconditioner, take seven dyadic point
updates, and certify a radius \(2^{-650}\) box strictly
inside the archived box. The replay checks both
\(\|P f(c)\|_\infty<r/2\) and
\(\|I-PJ_f(B)\|_\infty<1/2\) for that box, with the
archived root equations and 896-bit directed arithmetic.
Thus this is an independently verified contraction
enclosure of the **same** sealed root, not a new fitted
head or an assumed convergence of the point updates.

### Exact lifting and the last cut

For the \(a\)-projections, use signed compactification
and Bernstein sign exclusion as in the companion.
Where all interval Bernstein signs are separated and
their variation is one, Descartes' rule guarantees only
one root in the box and the endpoint signs give an
opposite-sign bracket. Bisection with verified signs then
only refines that bracket. All other pieces use the
original subdivision rule. For the lifted cubics, their
two quadratic critical points, when separated, give
monotone pieces with certified signs; otherwise use the
same Bernstein fallback. The finite bounds are the
usual Cauchy bounds on the cubic roots. Thus neither
ordering nor numerical root multiplicity is presumed.

The exact counts for \((z,j)=(a,1),(a,b),(b,1),(b,a)\)
are respectively \(32,39,27,34\) old-frame boxes and
\(92,117,79,102\) lifted boxes in \(w\). After evaluating
the third cubic, one lift per old-frame box survives.
For all 132 retained lifts, recover \(T,\tau\) by the
same terminal and scalar projectors and apply the paid
commutator reconstruction from the affine companion.
The four residual margins are \(>2^{-11},>2^{-14},
>2^{-6},>2^{-5}\), respectively. All divisors and clock
distinctness checks separate. This eliminates all four
orientations.

Run `python3 -B sdirk16-nonsparse-affine-generic-completion.py`
beside the affine second-label-\(1\) script and its existing
providers. This is a written proof with exact directed arithmetic,
not a Lean theorem.
