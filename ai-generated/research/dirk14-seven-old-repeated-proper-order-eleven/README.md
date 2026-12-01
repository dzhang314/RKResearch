# Non-reflected repeated proper donor: exact real 20-stage order eleven

This is a new **literal lower-triangular real 20-stage DIRK of exact
ordinary order eleven** on the
[repeated-proper degree-13 scalar geometry](../dirk14-seven-old-repeated-proper-donor/README.md).
It preserves the two genuinely zero-weight first helpers, the separated
pair with opposite weights \(+1,-1\), and a different live repeated
proper label with nonzero pooled weight. Root order here always means
the original physical coefficient matrix, not a condensed or pooled
matrix. The method is **not** an order-fourteen stage bound.

The predecessor proves the same topology at ordinary order ten and
excludes order twelve on its fixed rule in the stated old-bank and
localized-defect chart. The construction here lands exactly one
order higher. Its tie \(D_2=\lambda h+\eta d\) is **forced** by
two true unpadded actions, not imposed when proving necessity.

## Original order-eleven budget and the forced tie

Keep the exact predecessor scalar nodes, chronology, old rows, and
three literal restores. All symbols \(B,I,J,U,X,u,x,P_7,\kappa\)
are as in that packet. In particular \(r_-,s,t,v,r_+,\ldots\)
are the successive ordinary positions and \(r_-=r_+=r\);
\(W=\operatorname{ev}(B(U)(U-u)P_3)\) represents \(Z_7\)
after removing the three restores. Use the actual vectors
\(D_j=N^\top(wX^j)-wX^{j+1}/(j+1),\ d=D_1,\ h=N^\top d\),
with \(D_0=0\), local \(d_e=w_e x^2/2,\ d_f=w_f x^2/2\) at the
pair, and actual \(D_1,\dots,D_6\perp Z_7\).
The necessity argument permits arbitrary nonzero magnitude of the
opposite pair and arbitrary live split of the repeated pooled weight.

At ordinary order eleven the actual one-leaf read on any child
\(\tau\) of size at most nine, compared with the integrated pure
weight on its own root, gives \(d\perp Z_9\). All original trees
used have size at most \(|\tau|+2\). The actual two-leaf read for
\(|\tau|\le8\) similarly gives
\(D_0-2D_1+D_2\perp Z_8\) using size at most \(|\tau|+3\);
hence \(D_2\perp Z_8\). A unary residual is \(Nz_\tau\) plus an
evaluated old decoder correction of degree at most five, zero at the
old endpoints. A first unary step against local \(d\) gives
\(h\perp Z_8\). The actual size-eight bush extends \(Z_7\) by the
degree-seven endpoint-vanishing part, so both \(h,D_2\) annihilate
\(BP_5\) and the two helper units. Applying another unary step,
whose old correction both vectors kill, gives the genuine necessary
actions
\[
                       N^\top h,\ N^\top D_2\ \perp Z_7.
\]

For either marker \(m=h,D_2\) the nine distinct proper-site
pools take the form \(R_m(y)/(B(y)Q'(y))\) with
\(Q=P_7(U-s)(U-u)\) and \(\deg R_m\le2\). This is the null space
of six Vandermonde powers after multiplying by \(B\).
At ordinary labels its pooled ratio to weight is
\(R_m/W_0,\ W_0=(U-u)\kappa\). The actual \(r_+\) ratio has
one extra parameter \(\gamma_m\) beyond this pool. The two
helpers are zero; the separate terminal component is fixed by
\(N_{ff}=x\), so the co-site pool determines the early component.
Thus apart from that fixed terminal component a marker has four
coordinates \((R_0,R_1,R_2,\gamma)\).

For \(q_0=B(U)(U-u)(U-r)(U-s)\) and \(q_1=Uq_0\), the first
two ordinary rows vanish by their literal causal supports; the
pair and helper outputs vanish on \(W\). The latter at the
terminal row follows from \(h^\top W=0\) and \(d_f\ne0\).
The seven remaining weighted outputs of input \(q\) are the
Vandermonde values \(f_q(y)=I(\ell_y Jq)\),
\(\ell_y(T)=P_7(T)/((T-y)P_7'(y))\).
For a marker define the following two linear forms on its four
coordinates:
\[
 \mathcal A_q(R,\gamma)=\sum_{P_7(y)=0}\frac{R(y) f_q(y)}{W_0(y)}
                           +\gamma f_q(r),\qquad
 \mathcal S(R,\gamma)=\frac{R(s)}{W_0(s)}
                   -\sum_{P_7(y)=0}\ell_y(s)\frac{R(y)}{W_0(y)}
                   -\gamma\ell_r(s).
\]
The two necessary actions on \(q_0,q_1\) put the markers in the
same homogeneous kernel \(K=\ker(\mathcal A_{q_0},\mathcal A_{q_1})\).

Now take \(q_b=B(U)(U-u)(U-r)\). The first ordinary row \(r_-\)
still gives zero by causality, but the second \(s\) row can have
a weighted output \(a_b\). The seven forced tail outputs are
\(f_{q_b}(y)-a_b\ell_y(s)\), by the same actual moments.
Both marker types must therefore satisfy
\((\mathcal A_{q_b}+a_b\mathcal S)(m)=0\) with the **same**
literal coefficient \(a_b\). Rational quotient arithmetic modulo
\(P_7\) evaluates these forms exactly, with inverse of \(W_0\)
guaranteed by the predecessor. The four-row determinant of
\(\mathcal A_{q_0},\mathcal A_{q_1},\mathcal A_{q_b},\mathcal S\)
is nonzero over the rationals, with residue 65266 modulo 65521.
Thus \(K\) is two-dimensional and the final two forms are independent
on it. The actual \(h,D_2\) must be proportional in these four
coordinates. Since \(h\) is nonzero on the final ordinary row,
this yields \(D_2=\lambda h+\eta d\) on every actual raw position:
the only leftover is a zero-sum split at the co-site.

## Exact marker targets and causal original matrix

Let \(y,z\) be the last and penultimate ordinary reverse \(X\)'s.
In a column with reverse clock \(a\), normalize all weighted taps by
its live weight. The final pair tap is \(2H_a/x^2\), with
\(H_a=h_a/w_a\); this uses the actual localized \(d\), not a
co-site variable substituted for a column. The final column's
actual moment equations of degrees zero, one, two, and the
penultimate column's quadratic support test give
\[
 \begin{split}
 H_y&=-x^2 y^2/[4(x-y)],\\
 \lambda&=2(3x-y)(x-y)/(3x^2),\\
 H_z&=-x^2 z^2(3y-z)/[4(x-y)(3z-y)] .
 \end{split}
\]
For example the penultimate reachable ordinary labels are \(z,y\);
applying \((T-y)(T-z)\) to the required three moments leaves
\(z^2(3y-z)/6+H_z(\lambda-2(x-y)(x-z)/x^2)=0\).
All divisions, including \(3z-y\), are separately strict.

Choose \(h\)'s four exact coordinates by the two equations defining
\(K\) and these two endpoint contacts for the ratios \(H_y,H_z\).
The \(4\times4\) pivot is live and the exact \(\mathcal S(h)\) is
nonzero, both with outward guards on isolated real nodes. Keep
the first ordinary weighted \(W\) output zero. Set the next \(s\)
row's weighted output functional to
\[
                            a(q)=-\mathcal A_q(h)/\mathcal S(h).
\]
It vanishes on \(q_0,q_1\); hence it factors through the two
evaluations available at \(s\). One may obtain its two coefficients
from \(q_b\) and \(q_a=B(U)(U-u)(U-s)\), leaving no fitting
equation. Each remaining weighted \(W\) output is
\(f_q(y_i)-a(q)\ell_i(s)\). The first such row sees three distinct
evaluations. Its earlier one-dimensional kernel from the
predecessor is \((U-u)L\), where \(a\) vanishes; so the true
first-six-tail attachment still pays causality. Every subsequent
row sees all four independent evaluations.

Fix the terminal-column taps in ordinary positions by
\(w_fN_{fj}=2h_j/x^2\) and \(N_{ff}=x\). Correct the weighted
ordinary block on only its last three rows so that its column
moments of orders \(0,1,2\) are
\[
 w_j X_j^{\ell+1}/(\ell+1)+\mathbf1_{\ell=2}\lambda h_j
                                        -X_f^\ell w_fN_{fj}.
\]
The \(3\times3\) weighted-power map of their distinct clocks is
invertible. At the final two columns its otherwise upper-triangular
taps are **exactly zero** by the already paid singleton and
penultimate conditions. The three residual moment row functionals
annihilate \(W\) by the already exact moment assignments and
\(h\perp W\). Solving on these rows thus preserves **all** \(W\)
outputs. The terminal row again has zero \(W\) output.

Restore the first three chronological columns just as in the
predecessor. Direct conservation on the restores gives the true
\(D_0=0,\ D_1=d,\ h=N^\top d,\ D_2=\lambda h+\eta d\)
in those columns as well, with \(\eta\) fixed by their terminal
entries. The support and earlier moment arguments still give
\(D_1,\ldots,D_6\perp Z_7\). On \(W\) the actual \(N^\top h\)
vanishes by the definition of \(a(q)\); on the three restores
it vanishes by \(h^\top JS=0\), since each primitive \(JS_j\)
has the endpoint factor and degree at most six. Finally
\(N^\top D_2=\lambda N^\top h+\eta h\) also vanishes on
all of \(Z_7\). These are two actual unpadded action groups,
not a substitute that only checks scalar moments. The replay
encloses all seven reads for both groups and the two shallow
moment groups on \(BP_5\) and helpers.

## Literal original order census

Shallow size-eight profiles are killed by \(h,D_2\) using the
\(BP_5\) placements. Any nonshallow size-eight tree is unary
with a size-seven child, so the two actual adjoint groups above
also give \(h,D_2\perp Z_8\) on all the true residuals. For the
size-nine residuals, \(d\) kills shallow profiles by same-clock
cancellation. The nonshallow cases are one size-eight child,
or one size-seven child plus a leaf. The unary formula and
the one-leaf formula \(cNz_\tau\) plus an evaluated correction
give \(d\perp Z_9\) since \(c\) is constant on the two positions
supporting \(d\).

Now use the exact original defect lift and the high-child
induction of the predecessor. Through size eleven a large
child can have size 7 with at most three smaller siblings in
total size (all required defects already kill \(Z_7\)); size 8
with at most two (use \(d,D_2\perp Z_8\)); size 9 with at most
one (use \(d\perp Z_9\)); or size 10 alone (use \(D_0=0\)).
The integrated-weight identity reduces to original smaller
trees or smaller largest child, giving order eleven. All
336 earlier max-child-seven higher reads remain paid.

The replay rebuilds every physical row of the original matrix,
checks all 20 row sums, chronological sparsity, the opposite-pair
weights, and all seven old/new defect lifts. It encloses all
**3,047** original rooted identities through size eleven and all
336 retained size-seven-child paddings. The identities follow
algebraically from the preceding argument. At size twelve the
tree with three leaves and the size-eight bush strictly fails:
\[
 \frac{1363}{10^9}<
       b^\top[c^3\odot A(c^7)]-\frac1{96}
       <\frac{1364}{10^9}.
\]
There are 2,350 strictly separated failures in the 4,766
size-twelve checks; no equality conclusion is made from any
interval containing zero. Thus ordinary order is exactly eleven.

## Replay

Requires Python 3, SymPy and python-flint, plus the
[repeated-proper donor](../dirk14-seven-old-repeated-proper-donor/README.md)
patch SHA-256 c589977c25cd18e3a9c1853f9593b04d4e8218894995958b7271338dd30fe227
and its single literal P4 old-bank predecessor.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
