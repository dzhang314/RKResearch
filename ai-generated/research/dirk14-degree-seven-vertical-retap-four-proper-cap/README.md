# Four proper labels: rank two forces an impossible old Jacobi match

Keep the same literal old/new fold as in the [five-proper
retap theorem](../dirk14-degree-seven-vertical-retap-five-proper-cap/README.md),
except that the seven physical proper new rows have **exactly
four distinct proper off labels**. This allows every repeat
multiplicity pattern with that count. Old and new weights may
be signed or zero. The first new reverse row is the sole new
origin, and it may be shared with a measured old row. The first
nine old rows can have any nonzero uniform scale; all three
further actual clean rows and their causal earlier-clean taps
are allowed, with distinct measured old clocks and live
\(P_7+F_6\) decoder. The first appended row may coincide with
a dirty old clock. The statement excludes ordinary order 14
only in this scope.

## Rank one is impossible; rank two fixes both actual printed profiles

Use \(W_m^0\), \(M\), \(\pi\), and the vertical subspace \(K\)
from the five-proper theorem. Here \(\dim K=3\).
The original \(BP_3\) interpolation now gives \(W_9^0\subset K\).
The three steps from \(W_{12}^0\) to \(W_9^0\) are strict:
any equality gives an \(X,M\)-invariant subspace inside \(K\)
containing \(D_1,D_2\), excluded by the same causal projection.
Thus their dimensions are \(0,1,2,3\), and \(W_9^0=K\).
The proper pools of \(D_0,\ldots,D_4\) vanish, using reflected
bushes separately for the possible origin entry of \(D_0\).
At least two proper pools are live by the original positive
degree-thirteen square test.

The proper projection of \(M K\) must have rank at least two,
since otherwise the scalar-only retap theorem applies with
the zero pooled \(D_4\). But \(M K\subset W_8^0\). The two original
size-seven and size-eight residuals from \(d=c^3h,cd=c^4h\)
give the evaluations of \(D(d),D(cd)\) up to sign. Their four
proper group values are independent: they are \(B\) times
independent degree-at-most-two polynomials by the already live
first-nine rank, and \(B\) is nonzero on all four off labels.
Hence \(\pi W_8^0\) is their two-dimensional annihilator,
and the projected rank is exactly two.

For each true size-eight print \(T^{\rm full}\) in
\(\{\rho_6,A(c^3h)\}\), its new residual \(\Gamma=Z(T^{\rm full})\)
has equal values within each proper group, since \(K\subset W_8\).
The four common numerical values of \(\Gamma\) must be in the span of
the two actual decoded polynomials \(D(d),D(cd)\), by the
identified annihilator. Thus for each print the full measured
values, away from the possible new-origin exception, are
a polynomial \(L_T\in P_7\) with
\[
                 L_T-D(T_{\rm old})\in\operatorname{span}(D(d),D(cd)).
\]
The five measured old values are the actual ones because both
added polynomials vanish there. Their genuine positive-power
moments through six vanish by the rooted tests and exact scalar
degree thirteen. Each vanishes at \(X=1\). Therefore each is
a multiple of \((X-1)J_6(X)\), by positivity of the Jacobi
weight \(X(1-X)\). The first actual clean \(A(c^3h)\) print
is nonzero, so the inherited pure endpoint \(a=1-\lambda\)
is a root of \(J_6\) and that amplitude is live.

## Original old obstructions, including the two repeated first clocks

The two polynomial amplitudes must be proportional on all
measured old points. Since both differences from their original
decoders belong to the same two-dimensional space, their
proportional difference from the measured columns lies in
\(F_6+\mathbb R d+\mathbb R cd\) on the original old stages.
On the first nine rows the actual coefficient of \(\rho_6\)
in \(A_o(c^3h)\) modulo these six columns is exactly \(-14/69\),
unaffected by uniform scale. Therefore the two actual clean
measurements must have this ratio at the **first** appended
clock \(u\). There is no division by a merely assumed nonzero
sixth amplitude: the ratio conclusion itself makes the sixth
amplitude live, because the actual first marked action is nonzero.
The replay checks the literal first-clean factor
\[
 A_o(c^3h)_u+\frac{14}{69}\rho_6(u)
   =\frac{u^3(u-1)^3(5u-2)^2(7u-6)^2}
           {7245(35u^3-60u^2+30u-4)}
\]
in unscaled units. The denominator is guarded by the original
first-clean low-feature pivot and primitive gcd. Thus only
\(u=2/5\) or \(6/7\) could survive. They are physically possible
old repeated clocks and are not silently removed.

For these two points the actual first-nine data supply a
covector \(\ell\) killing \(F_6,d,cd\) and evaluating the original
unscaled \(\rho_6\) to one. If
\(L_\rho-D(\rho_{6,o})\) lay in the asserted two-axis span, the
same \(\ell\) applied to actual first-nine evaluations would give
\(\ell(L_\rho(X_o))=\lambda^7\). The live printed amplitude is
fixed by \(L_\rho(1-\lambda u)=\lambda^7\rho_6(u)\), so the
explicit necessary equation is
\[
 \rho_6(u)\sum_{i=1}^9\ell_i c_i J_6(1-(1-a)c_i)
                  - u J_6(1-(1-a)u)=0 ,
\]
with unscaled first-nine clocks \(c_i\) and unscaled physical
\(\rho_6(u)\). Its denominator-cleared polynomial is coprime
to \(J_6(a)\) for **both** actual \(u\)'s, as checked by exact
rational polynomial arithmetic. This contradiction does not
depend on the two later clean clocks or any of their taps.

The proximal old repeat cases are therefore included, without
assuming nonzero measured scalar weights or making a
full-tableau transport of same-clock stages.

## Exact replay

The only executable predecessor is the original unscaled
clean-row source; the rank-one retap is used in the written
argument, not imported into the arithmetic.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
