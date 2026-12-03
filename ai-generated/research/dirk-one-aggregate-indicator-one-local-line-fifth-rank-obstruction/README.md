# One actual multi-row indicator and one localized line cannot have just one fifth direction

**Exact statement.** In a characteristic-zero field, let
\(A\) be lower triangular, \(c=A1\), \(Ac=c^2/2\).
The first two distinct nonzero physical clocks are
\(\sigma,\tau\) in either order. Let \(U\) be spanned
by a literal indicator \(e\) of an arbitrary nonempty
set of physical \(\sigma\)-rows, including the true
\(\sigma\)-debut, and by a vector \(g\) supported at
\(\tau\), nonzero at its true debut. Assume a
three-dimensional \(W\supset U\) paying
\(H_2,H_3,AH_2\in U,\ AU\subset W,\ H_4\in W\),
where \(H_j=Ac^j-c^{j+1}/(j+1)\).
If two distinct nonzero clocks occur outside the
indicator support and the entire \(\tau\)-block,
these hypotheses are impossible. The indicator need
not be a singleton, and a different physical row
at its numeric clock can lie outside the indicator.
No rows are folded or moved.

## Literal aggregate substitution and its two collision regimes

Take the first two distinct nonzero outside clocks
\(a,b\) in physical order. Neither can occur before
the \(\tau\)-debut: if \(\sigma\) was first, every
earlier \(\sigma\)-row before the first other
distinct nonzero label has \(H_2=\sigma^3/6\ne0\)
by true \(C(2)\), hence lies in the indicator.
This uses only the support of \(e\), not its size.

At any physical row \(i\), the sole needed \(\sigma\)
quantity is
\[
                s_i=(Ae)_i=\sum_{j:\,e_j=1} A_{ij}.
\]
All future terms of this genuine aggregate are
zero. At the first outside row \(a\) the possible
nonzero scalar input labels are the \(\sigma\)
indicator, the \(\tau\)-block, and the row's own
clock \(a\). At each \(\tau\)-row through the
\(b\)-debut, the additional nonzero physical
source is the aggregate of **outside nonmask**
\(a\)-rows. This is kept disjoint from the
indicator sum even if \(a=\sigma\) numerically.
These two aggregate sums reproduce exactly the
scalar powers at every actual row used below.

If \(Ae\in U\), \(s_a=0\) and the paid cubic
\(x(x-\tau)(x-a)\) gives \(a=2\tau\).
Otherwise choose \(\gamma\) with \(H_4-\gamma Ae\in U\).
Again \(s_a=0\) would force \(a=2\tau\), but then
the clock multiple of the cubic has nonzero
primitive \(a^4(5\tau-3a)/60\) despite zero
discrete input and zero fourth discrepancy.
Thus \(s_a\ne0\). For \(a\ne\sigma\), its
literal aggregate from the degree-three cardinal
is \(a^3(2\tau-a)/[12\sigma(\sigma-\tau)(\sigma-a)]\);
the degree-four term then determines \(\gamma\)
by the same polynomial formula as in the
[singleton calibration](../dirk-one-indicator-one-local-mask-fifth-rank-obstruction/README.md).
If \(a=\sigma\), the cubic itself pays \(a=\sigma=2\tau\)
without dividing equal labels; its clock multiple
gives \(\gamma s_a\ne0\). Here \(s_a\) is still
an aggregate over mask rows only, not the same-clock
sum that would include the outside diagonal.

For completeness, on each actual \(\tau\)-row
through \(b\), let \(T_i\) be the aggregate of
nonmask \(a\)-taps, \(i_0\) its true debut, and
\(u_i=g_i/g_{i_0}\). Then \(T_{i_0}=0\).
The actual \(C(2)\)-subtracted \(j\)-moment is
\(C_j+B_j(\sigma)s_i+B_j(a)T_i\), where
\(C_j=\tau^{j+1}(1/2-1/(j+1))\),
\(B_j(x)=x^j-\tau^{j-1}x\).
Calibrating \(H_2,H_3\) at \(i_0\) gives the
same two equations in
\(u_i-1,s_i-u_i s_{i_0},T_i\) as in the
singleton proof. If \(Ae\in U\), their middle
unknown is zero and \(a=2\tau\) makes the
remaining two independent.
Otherwise the actual \(H_4-\gamma Ae\) calibration
adds the third equation with middle coefficient
\(B_4(\sigma)-\gamma\). With columns in the
order \(C_j,B_j(\sigma)-\mathbf 1_{j=4}\gamma,B_j(a)\),
the independent signed determinant from the
fixed arithmetic is
\[
 \frac{a\sigma\tau^3(\sigma-a)(\tau-a)^4(\sigma-\tau)}
                       {10(2\tau-a)}
 \quad(a\ne\sigma),\qquad
 \gamma\tau^6/2\quad(a=\sigma=2\tau),
\]
nonzero by the guards just earned. The conclusion
is \(u_i=1\) on the actual \(\tau\)-prefix. This
calibration uses only aggregates of earlier
physical raw taps, not equality of any future
rows.

Consequently on the true principal prefix through
\(b\) both generators are genuine literal indicators
of disjoint sets of rows. By causality the original
low identities restrict to that prefix; if needed
enlarge the restricted \(W\) to dimension three.
The [two-indicator primitive obstruction](../dirk-two-indicator-mask-one-fifth-direction-obstruction/README.md)
applies to these same two outside clocks and
contradicts the nonsingular cubic/quartic primitive
matrix. Thus the extension to a multi-row first
indicator uses exactly the existing determinant,
with no new blending or assumptions on numerical
ordering.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The receipt pins the exact singleton calibration
and re-runs its appropriate backend. Additional
exact controls compare the literal raw and actual
aggregate scalar reads, keeping the two sums distinct
in both the regular and the \(a=\sigma\) collision.
No compiler is used.
