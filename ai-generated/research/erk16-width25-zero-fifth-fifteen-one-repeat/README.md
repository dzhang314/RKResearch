# Fifteen seed labels with one repeated pair: pool separation and the literal last-five suffix

Consider an original strict explicit width-25 tableau of ordinary order
sixteen over a field with \(16!\ne0\), with original pure ranks
\((f_5,f_6,f_7,f_8)=(5,6,8,10)\) (grade is size minus one),
actual zero fifth fit, and **fifteen numerical reflected seed labels
on sixteen physical seed sites**. Let \(c=A\mathbf1\), \(y=1-c\),
and \(d=2A^{\mathsf T}(yb)-y^2b\).
There is exactly one repeated pair. Its reflected label is either one
or an internal root of the fixed beta Jacobi polynomial \(J_7\).
On the two physical rows of the pair the ratios \(b_i/d_i\) differ,
but \(b_iw_i/d_i\) agree for the true \(F_7\) seed line \(w\).
The last five physical seeds are stages 20–24, and the terminal
weight is \(1/72\). This is an actual repeated-label structural
result, not an exclusion or a conclusion about fifteen singletons.

## 1. One repeated pair supplies the missing signed profile

The [full-eighth census](../erk16-width25-full-eighth-lower-middle-census/README.md)
and the
[zero-fit structure](../erk16-width25-single-step-zero-fit-seven-seeds/README.md)
give eight literal blind rows with \(b=d=0\), the actual terminal
\(t\) with \(y_t=d_t=0\), \(b_t\ne0\), and a true \(w\in F_7\)
whose physical seed read spans the rank-one read of \(F_7\).
The two seed reads \(w,Cw\) are independent.
The count \(16+8+1=25\) exhausts the physical sites, so the
original origin belongs to the seeds. There is exactly one pair
of seed positions with a shared reflected clock; call the pair
\(\mathcal P\) and its numerical label \(a\). All other labels are
singleton. This uses no assumption about either position of the
pair in the actual ordering.

Let \(S(Y)\) be the monic hull of the fifteen numerical seed labels.
By the fourteen paid moments of \(d\), its pooled label masses
\(\bar d_\alpha=\sum_{y_i=\alpha}d_i\) equal
\(\nu/S'(\alpha)\) for one \(\nu\ne0\). The constant is nonzero:
a singleton has its actual \(d_i\ne0\).
The seven paid moments of \(dw\) give the pooled weighted read
\[
                        \sum_{y_i=\alpha}d_iw_i
                               =\frac{\nu Q(\alpha)}{S'(\alpha)},
                       \qquad \deg Q\le7 .
\]
This is just the dimension of the Vandermonde nullspace;
it does not replace any original coefficient by a pooled one.
In particular \(w_i=Q(y_i)\) at each singleton, and on
\(\mathcal P\), if \(u_i=w_i-Q(a)\), then \(\sum_{\mathcal P}d_i u_i=0\).
The polynomial \(Q\) is nonzero: if it were zero, the
nonzero physical seed read of \(w\) could occur only on the
pair, and the seed read of \(Cw\) would then be proportional
to it. This contradicts the earned two independent seed reads.

Put \(\varepsilon=\sum_{\mathcal P}b_i u_i\).
Ordinary scalar quadrature, together with the original zero
\(bY^kw\) moments for \(0\le k\le8\), gives
\[
             \int_0^1 Q(Y)f(Y)\,dY
                       =b_tQ(0)f(0)-\varepsilon f(a)
                           \qquad(\deg f\le8).               \tag{1}
\]
The actual \(w\)-read at the terminal is zero and the blind
weights are zero. At every physical singleton the difference
between \(Q\) and \(w\) is zero, so (1) uses precisely
the actual two-row discrepancy. Taking \(f=Yg\),
\(\deg g\le7\), shows \(a\varepsilon\ne0\), since otherwise
the paid eight-by-eight \(Y\)-Gram would force \(Q=0\).
In particular the repeated label is not the terminal's
reflected label zero.

If \(a=1\), tests \(f=Y(1-Y)g\), \(\deg g\le6\), in (1)
give \(Q\propto J_7\). If \(a\ne1\), the original origin is a
singleton, \(w_o=0\) implies \(Q(1)=0\), and tests
\(f=Y(Y-a)g\), \(\deg g\le6\), give
\[
                        Q(Y)\ \propto\
                              \frac{(1-Y)J_7(Y)}{Y-a},
                              \qquad J_7(a)=0 .
\]
The beta Gram is nondegenerate over every paid field by the
[unit replay for the distinct-sixteen case](../erk16-width25-zero-fifth-sixteen-distinct-jacobi/README.md).
The Jacobi endpoints are nonzero and its internal roots are
simple: at a putative multiple root away from \(0,1\), its
differential identity
\(Y(1-Y)J_7''+2(1-2Y)J_7'+70J_7=0\) rules out the lowest
nonzero derivative term. The exact companion replay checks
this identity and the endpoint masses. Thus \(Q(0),Q(a)\ne0\).
Lobatto quadrature on \(0,1\) and the seven roots of \(J_7\)
is exact through degree fifteen: divide the test by their
degree-nine hull and use beta orthogonality against the
quotient of degree at most six. Compare (1) using \(f=1,Y\).
Writing \(\mathcal B_a\) for the fixed Lobatto weight at
\(a\), this gives
\[
                         b_t=1/72,\qquad
                         -\varepsilon=\mathcal B_a Q(a).
\]
This is a value for the signed discrepancy, not an assertion
about the individual pair weights.

## 2. Two actual pair functionals are independent

Since \(\varepsilon\ne0\), the two \(w_i\) at \(\mathcal P\)
are different: if they agreed, their weighted \(d\)-mean
\(Q(a)\) would be this common value, giving \(u_i=0\) for each.
The \(b_i/d_i\) ratios must also differ; equality would give
\(\varepsilon=\text{constant}\cdot\sum_\mathcal P d_i u_i=0\).
This earns independent \(b\) and \(d\) rows on the pair in its
**actual physical coordinates**, without assuming \(b_i\ne0\)
on both.

For the additional coefficient equality, the ordinary \(bY^kw\)
moments yield
\(\sum_{y_i=\alpha}b_iw_i=P(\alpha)/S'(\alpha)\), \(\deg P\le5\).
The ordinary genuine \(b(w^2)\) moment is zero (grade fourteen).
On replacing one copy of \(w\) by the numerical polynomial
\(Q(y)\) the pooled term vanishes, since \(PQ\) has degree at
most twelve and hence its Lagrange leading coefficient is zero.
Only the actual difference on the pair remains, giving
\(\sum_\mathcal P b_iw_i u_i=0\).
The vector of these two \(u_i\)'s is nonzero and is also killed
by the actual \(d\)-row. Its annihilator is therefore the
one-dimensional \(d\)-line, so \(b_iw_i/d_i\) agree across
both physical pair positions.

If \(a=1\), the original origin is in the pair, with \(w_o=0\).
Its mate has different \(w\)-read and is therefore individually
zero-weight by the equality just proved. Equation (1) then
gives \(b_o=\mathcal B_1=1/72\) as well.
More generally if \(P=0\), all actual \(b_i w_i=0\) also
on the pair by the same equality; the distinct pair reads
and \(\varepsilon\ne0\) then put its nonzero mass on exactly
one zero-\(w\) member. No order-preserving shear is claimed
for the case \(P\ne0\).

## 3. The repeated label does not hide a physical blind column in the suffix

Let \(g\) be an original blind row with at most five distinct
later seed labels. The
[grade-nine band](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives zero later \(d\)-tap moments for exponents zero through
four, because \(Ae_g\in F_9\subset E_9\).
Thus the pooled \(d\)-tap at each such label is zero.
The ordinary probes \(bY^k Ae_g=0\) for \(0\le k\le5\)
likewise give zero pooled \(b\)-tap at every later live label
(the at most five seed labels plus the terminal label).
Every later singleton seed tap vanishes individually, as does
a repeated label if only one of its rows is later.
If both pair rows are later, their label \(a\ne0\) is distinct
from the terminal. The two independent \(b\) and \(d\) rows
from Section 2 force both original pair taps to vanish.
The terminal tap then vanishes too, including if its label
zero coincides numerically with a singleton seed.

All such blind columns can be deleted simultaneously: they
have zero weight and no retained row uses any deleted column.
The [nonzero-ring width floor](../erk16-arbitrary-ring-floor25/README.md)
rules out any deletion. In particular no blind may occur among
the last five physical seeds, which are stages 20–24, since
there are no other nonseed/nonblind rows except the terminal.
At the penultimate stage the identity
\(d_{24}=-y_{24}^2 b_{24}\) also forces \(y_{24},b_{24}\ne0\),
whether that individual seed row is the mate or a singleton.

Run the exact scalar unit replay with Python and python-flint:

    python3 replay.py
