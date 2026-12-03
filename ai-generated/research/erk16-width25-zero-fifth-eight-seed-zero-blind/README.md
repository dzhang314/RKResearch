# The normalized eight-seed zero-blind alternative is impossible

Consider an original strictly explicit width-25 tableau of ordinary
order sixteen, with actual pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
zero fifth fit and exactly eight reflected seed labels. Work in
characteristic zero or \(103\) and use the
[eight-seed normalization](../erk16-width25-zero-fifth-eight-seed-normalization/README.md).
Assume the **zero blind tap** alternative of the
[normalized suffix dichotomy](../erk16-width25-zero-fifth-eight-seed-suffix/README.md):
every output-bearing row has zero actual restriction of its
\(A\)-row to the blind carrier. Then the chart is impossible.
This is a separate conclusion independent of the live-blind
provider-count exclusions, which are not used here.

## 1. Earn raw quadratic blind rows without a nonzero output-blind read

Write \(C=\operatorname{diag}(c)\) on all physical stages and
\(\mathcal H\) for the original eight literal blind axes. Even in
the zero-blind-tap alternative, the common functional \(\ell\)
from the suffix proof is defined by
\(F_7\cap\mathcal H=\ker\ell\); its first three clock moments
\(\ell,\ell C,\ell C^2\) are independent, and the first two
cut out \(F_6\), all three cut out \(F_5\).
For each actual silent seed row \(s\), restriction of its
\(A\)-row to \(\mathcal H\) kills \(F_5\), since
\(AF_5\subset F_6\) and the latter vanishes on seed rows.
Therefore there is a quadratic \(P_s\) with
\[
                         A_{s,g}=\ell(e_g)P_s(c_g)
                                    \quad(g\ {\rm blind}).
\]
This equation also holds on each individual \(\ell\)-null
blind axis; it is the dual-kernel representation, not a division
by a clock or a possible zero value \(\ell(e_g)\).

The normalized true \(F_7\) seed generator \(w\) has zero read
at the output-bearing mate of **each** pair. With \(y=1-c\),
let \(S(Y)\) be the hull of all eight distinct reflected seed
labels. Its weighted pair trace satisfies
\[
        d_s w_s=\rho/S'(y_s),\qquad \rho\ne0 .
\]
Indeed the degree-six annihilation of the signed pair trace and
the rank-two \(E_8\) trace give the nonzero seven-by-eight
Vandermonde kernel from the normalization proof. Each actual
silent \(d_s\ne0\) by the signed-pair census and \(S'(y_s)\ne0\)
by distinctness. Hence **every** \(w_s\) at a silent seed is
nonzero, including each of the five which will be divided by
below. This is not inferred from the signs of any \(b\)'s.

Choose actual \(v_0,v_1,v_2\in\mathcal H\) with
\(\ell C^k(v_m)=\delta_{km}\) for \(0\le k,m\le2\).
Then \((Av_m)_s=[X^m]P_s\) at every silent site.
At its output-bearing mate all three values are zero by the
zero-blind hypothesis. Since \(v_2\in F_6\), \(Av_2\in F_7\),
so the quadratic coefficient of \(P_s\) divided by \(w_s\)
is constant on the seed labels. Since \(v_1\in F_7\),
\(Av_1\in F_8\); the seed values there are in the true span
of \(w,Cw\), so the linear coefficient divided by \(w_s\)
is affine in \(c_s\).
For \(v_0\in\mathcal H\subset F_8\), use \(Av_0\in F_9\subset E_9\).
The
[actual \(E_9\) band](../erk16-width25-full-eighth-lower-middle-census/README.md)
kills this column by \(dY^k\) for \(0\le k\le4\).
Since each output-bearing mate has zero \(Av_0\) read, the
weighted silent values \(d_s(Av_0)_s\) are
\(S'(y_s)^{-1}\) times a polynomial of degree at most two in
\(y_s\): this is exactly the three-dimensional interpolation
kernel of the five weighted powers at eight distinct labels.
Dividing by \(d_s w_s\) gives the constant coefficient of
\(P_s\) divided by \(w_s\) as a quadratic in \(c_s\).
We have thus earned one actual bivariate polynomial
\[
       A_{s,g}=\ell(e_g)w_s Q(c_s,c_g),\qquad
       Q(r,X)=Q_0(X)+r(q_{01}+q_{11}X)+q_{02}r^2,
       \quad\deg Q_0\le2.                                  \tag{1}
\]
There was no normalization by a nonzero common output tap.

## 2. The last three tests read only blind columns at the first five rows

The [zero-blind grid timing argument](../erk16-width25-zero-fifth-eight-seed-grid-timing/README.md)
puts all seven internal zero-output copies before the first
nonorigin output. Enumerate these copies as \(s_1,\ldots,s_7\)
in actual physical order and put \(a_j=c_{s_j}\). Their
nonzero forward clocks form the seven internal fixed Lobatto
labels, each used exactly once among these seven providers.
For \(i=5,6,7\), set
\[
                    f_i(X)=X\prod_{k\ne i}(X-a_k).
\]
Its degree is seven and it vanishes at every seed clock
except \(a_i\). At a first-five physical row \(s_j\), \(j\le5\),
the only possible nonzero earlier **seed** read would be at
that clock. The silent row \(s_i\) is no earlier than \(s_j\);
the output-bearing mate at the same clock is later than all
seven providers. Thus strictness kills both. The original
origin, and its possibly earlier silent mate, have clock zero
and never contribute. The terminal is physically last. These
exhaust nonblind rows. Blind rows with repeated numerical
clocks are retained separately in the actual \(A\)-sum.
It follows from (1) that
\[
       \frac{(A f_i(c))_{s_j}}{w_{s_j}}
            =\sum_{g\ \mathrm{blind}}\ell(e_g)Q(a_j,c_g)f_i(c_g)
\]
is a quadratic in \(a_j\) with coefficients independent of \(j\).
There is no need to assume that every blind row is physically
earlier, since the forbidden taps in (1) are literally zero.

When the true primitive \(I_{a_j}(f_i)\) is subtracted from
\((A f_i(c))_{s_j}\), only the exponent-six and exponent-seven
monomials can give nonzero defects. The lower ones belong to
\(F_6\) and vanish there. The exponent-six defect \(D_7\in F_7\)
has constant read after division by \(w_{s_j}\), and exponent
seven \(D_8\in F_8\) has affine read after that division.
Thus
\[
            \left(I_{a_j}(f_i)/w_{s_j}\right)_{j=1}^5
                       \in \operatorname{span}(\mathbf1,a,a^2).
\]
Let \(V\) be the span of the three fixed integral columns
\(L_i=(I_{a_j}(f_i))_{j=1}^5\), \(i=5,6,7\);
let \(C_a=\operatorname{diag}(a_1,\ldots,a_5)\) and
\(v=(w_{s_j})_{j=1}^5\).
The actual tests therefore give
\(V\subseteq \operatorname{span}(v,C_a v,C_a^2v)\).
Since \(V\) has checked rank three, this is equality.

## 3. The intersection line is not closed under the required square mark

The exact replay checks that \(V\cap C_a^{-1}V\) is a line
and that \(C_a^2\hat v\notin V\) for a nonzero generator
\(\hat v\) of that line. The actual \(v,C_av\in V\) force
\(v\) to be a nonzero scalar multiple of \(\hat v\), whereas
equality of the three-spaces also requires \(C_a^2v\in V\),
contradiction.

For the replay the monic beta \(J_7\) has seven simple reduced
roots away from \(0,1\) in \(\mathbb F_{103^4}\). There are
\(\binom75\cdot5=105\) geometries, one for each first-five
subset and its distinguished fifth row. The last-three
ports are then that distinguished row and the two complementary
providers. Actual reordering within the first four positions or
of the last two only permutes the fixed coordinates or columns.
No first-output clock is used as a scale.
The script computes the two annihilator rows of \(V\);
those same rows applied to \(C_av\) give a four-row system
of rank four. A nonzero generator of its one-dimensional
kernel is chosen by a free coordinate, and adjoining
\(C_a^2\hat v\) to the three \(V\) columns gives rank four
each time, by explicit nonzero comparisons.

In characteristic zero, use the finite free algebra generated
by the monic Jacobi roots over \(\mathbb Z_{(103)}\). At any place
over \(103\) all seven roots have distinct reduction and every
coefficientwise integral used is integral. Gaussian elimination
at the same unit pivots gives qualifying characteristic-zero
annihilator rows and a nonzero kernel generator reducing to the
checked one. The final rank-four minor lifts, so the contradiction
holds in any characteristic-zero tableau field as well.
This avoids any reduction of an actual tableau or of the
true \(w_s\)'s.

Run the standalone replay with Python and python-flint:

    python3 replay.py
