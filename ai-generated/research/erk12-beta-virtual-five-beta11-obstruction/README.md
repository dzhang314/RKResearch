# A grade-six residue obstruction to real first Beta eleven

Fix the shorter virtual order-five head of the
[exact first-Beta-ten fixture](../erk12-beta-virtual-five-three-family-ten/README.md):
the six original Fehlberg rows and the three affine rows
\(L+t(B-L)\), \(t=0,-1,2\), on those donors. Allow any
common nonzero real scale \(e\), and append ten strictly
explicit ordinary rows \(x,y,z_1,z_2,z_3,w,d,a,b,c_*\)
in that physical order. Assume:

* The origin, \(e\), and the ten ordinary clocks are distinct.
* The five original rough weights and the first ordinary
  weight at \(x\) are zero. All nine subsequent ordinary
  weights are nonzero. The origin and family weights are
  unrestricted.
* \(x\) is pointwise nominal through actual rooted size five.
  Every later ordinary row is pointwise nominal through
  actual rooted size six.

Then **no true first-Beta row through eleven exists**.
The proof allows any terminal clock and does not assume
any high vector ansatz, rank condition on higher stages,
or a particular choice of early taps. In particular the
proposed six-full-adjoint \(k=0,\ c_*=1\) chart closes.
The exact first-Beta-ten fixture stays valid.
Releasing one or more *paid* size-six profiles is outside
this proof, as is a different head or ordinary width 20
in general. No new ordinary upper or lower is claimed.

The separate [nine-gate evaluator](gates.py) derives
and exactly checks the planned regular six-full-adjoint
continuation, by tracing the literal normalized receipts
and three actual through-six raw input states.
The obstruction below does not require solving any
nonlinear system numerically.

## The actual grade-six source states

Use normalized \(F_\bullet=\mathbf1\) and
\(F_{[t_j]}=\prod_j |t_j|AF_{t_j}\), with nominal
profile \(c^{|t|-1}\), actual through-\(n\) span
\(\mathcal V_n\), and literal clock multiplication \(C\).
Write
\[
 \ell_1 f=\int_0^1(1-X)f(X)\,dX,\qquad
 I f(X)=\int_0^X f .
\]
The true first-Beta-eleven assumption is
\(pF_t=\ell_1 X^{|t|-1}\) on every rooted \(t\)
through eleven, not only on its flats.
Appending a root leaf is literally \(C\).

The fixed first nine physical rows have ranks
\(6,7,8\) through sizes four, five, six.
Adding the nominal coefficients gives \(6,9,12\).
These exact rational old ranks are checked directly;
common nonzero scaling preserves them by homogeneous
row scalings and changes of scalar coefficient basis.

Zero-nominal through-five combinations give a
four-dimensional subspace supported on the five
old rough rows. Its first clock multiples complete
the full five-space by size six, as checked on the
old literal. These combinations have zero nominal
polynomial, so they are physically zero on all the
new rows as well as the entire affine family and
origin. Thus the five original rough units are
actual, with zero nominal data, by grade six.

Old-zero true size-through-five combinations have
nominal polynomials \(f\) of degree at most four
with \(f(0)=f(e)=I f(e)=0\).
The latter equation follows because the literal
virtual \(B_5\) reads zero on all old-zero inputs.
The old rank difference is two, so these conditions
describe the whole nominal residue space.
In particular take the combination with
\(I f=X^2(X-e)^2\).
Then \(A v_f-I f(C)\) has zero nominal data,
vanishes on every later truthful through-six row,
and is zero at the origin and on the whole affine
family. At \(x\) the old physical inputs of \(v_f\)
are zero and the residual equals
\(-x^2(x-e)^2\ne0\).
Remove the actual rough axes; this gives the pure
physical first-dead unit with zero nominal data
in \(\mathcal V_6\).

The actual order-six primitive error of a size-five
bush, \(5A F_t-C^5\), has early slope \(e^5/208\)
in \(u=(t-1)/2\) and zero intercept because \(B\)
is truthful through child size five. Removing the
rough and first-dead units gives its nonzero **pure
physical family slope** in \(\mathcal V_6\).
All later rows are pointwise nominal. The slope
calculation is exact: the unscaled primitive
\(B C^4-L C^4=1/2080\).
In fact the linear and square tests on this direction
force the \(p\) family moments \(\mu_1=\mu_2=0\);
the argument below allows \(\mu_0\) to vanish or be signed.

Now old-zero through-six shape combinations have
a four-dimensional nominal image by the \(8/12\)
rank difference. Any such image vanishes at 0
and \(e\): virtual evaluation at \(e\) is the
truthful \(B_5\) intercept of the affine family.
Hence this image is exactly
\(X(X-e)\mathbb R[X]_{\le3}\).
For a chosen polynomial in it, start with a
combination zero on the first nine physical
coordinates and subtract its \(x\) coordinate
using the **actual zero-nominal** first-dead unit.
On every ordinary row after \(x\) its physical
value is now the desired polynomial. In particular
the three monic prefix polynomials
\[
 \begin{split}
 f_3&=X(X-e)(X-y),\\
 f_4&=f_3(X-z_1),\\
 f_5&=f_4(X-z_2),\qquad f_6=f_5(X-z_3)
 \end{split}
\]
produce actual raw vectors \(v_j\in\mathcal V_6\),
\(j=3,4,5\).
Each \(v_j\) is zero at every physical predecessor
of the first nonzero coordinate \(z_{j-2}\).
It is also zero on all old rough, family and
unpaid \(x\) coordinates. Its tail values are
exactly \(f_j(c_i)\).
The literal rational check constructs the entire
three rooted combinations, rather than replacing
a raw donor state by a pure polynomial.

## An unavoidable late carrier

For \(k\ge0\) let the polynomial density
\[
 T_{k+1}(X)=\frac{\int_X^1(1-t)t^k\,dt}{1-X}.
\]
The truth of the full rooted equations gives
\((p C^k A-p T_{k+1}(C))v=0\) on
\(\mathcal V_{10-k}\).
Indeed for a normalized child of size \(n\) the
unary and \(k\)-leaf extensions give the left row,
and the right row pays the equally exact Fubini
identity
\(\ell_1[X^{n-1}T_{k+1}]=\ell_1[X^{n+k}]/n\).
Linearity gives the stated identity on actual
spans, regardless of the choice of a representative.
In particular every scalar moment of \(p\) through
degree ten is \(\ell_1\).

Let \(N\) be the monic nodal on the eleven
distinct scalar coordinates
\((0,e,y,z_1,z_2,z_3,w,d,a,b,c_*)\).
When a row annihilates \(\mathcal V_9\) or
\(\mathcal V_{10}\), it kills each original rough
unit, \(x\), and the pure family slope, by grade six.
On the actual affine family through these sizes
it therefore acts by a single constant coefficient
at \(e\). Any difference from an all-scalar
virtual lift is supported on the early family
and is a multiple of its \(\Theta\);
none of that component affects late donor reads.
The scalar annihilator of pure powers through \(q\)
on these eleven nodes has values \(U(c_i)/N'(c_i)\)
with \(\deg U\le9-q\). This is the Lagrange leading
coefficient rule: successive moments eliminate
the leading coefficients of the numerator.

Let \(S=pA-pT_1(C)\), true null through ten.
Its scalar numerator is constant.

* If \(c_*\ne1\), the strict last column gives
  \(S_*= -p_*T_1(c_*)\ne0\).
  Thus the actual scalar carrier \(\Pi=S\) has
  nonzero constant numerator \(\kappa\).
  Since it kills \(\mathcal V_{10}\), it gives
  \(\Pi C^\ell A v_j=0\) for \(\ell\le3\).
* If \(c_*=1\), that same last coordinate makes
  the constant numerator zero. Thus \(S\) has
  zero scalar projection. Put \(\Pi=pCA-pT_2(C)\),
  true null through nine. Its scalar numerator
  is linear or lower and vanishes at the actual
  last clock 1, so is \(\kappa(X-1)\).
  The constant \(\kappa\) is nonzero: at the
  penultimate clock \(b\) only the last receiver
  contributes, so \(pCA=pA\) on that column.
  The vanishing scalar \(S\) then gives
  \(\Pi_b=p_b(T_1-T_2)(b)=p_b(1-b)^2/3\ne0\).
  This carrier gives
  \(\Pi C^\ell A v_j=0\) for \(\ell\le2\).

Write the two cases uniformly with \(s=0,1\),
respectively, and \(\Pi_i=\kappa E(c_i)/N'(c_i)\),
where \(E=1\) or \(X-1\). Any early component on
\(\Theta\) is irrelevant because \(Av_j\) is
strictly supported after \(z_{j-2}\).
The \(p\)-adjoints on \(\mathcal V_6\) give,
for \(0\le k\le4\),
\[
                   p C^k A v_j=\ell_1[X^k I f_j].
\]
Here \(p T_{k+1}(C)v_j=\ell_1[T_{k+1} f_j]\)
uses pure scalar quadrature within degree ten:
\(f_j\) vanishes on all the earlier scalar
nodes, and \(v_j\) is its genuine physical lift
on the remaining ones.

## Elimination of all late clocks from the residue tests

Fix \(j=3,4,5\). By strictness \(Av_j\) is
supported only on the last \(m=10-j\) actual
receivers, all live ordinary sites.
Let \(Q\) be their nodal, so \(N=f_{j+1}Q\).
Set \(a_i=p_i(Av_j)_i\), actual signed
weighted coordinates. The five true \(p\)-moments
show that the normalized raw values have the form
\[
 a_i Q'(c_i)=
        \ell_1[I f_j\, Q/(X-c_i)]+A_0(c_i),
                              \qquad \deg A_0\le m-6 .
\]
Here a negative degree means the zero polynomial.
The first term is the exact cardinal solution for
the finite receiver polynomial integration problem.
The second is the full barycentric freedom, since
it annihilates receiver powers through four.

For a live scalar receiver, quadrature gives
\[
 p_i=\frac{S_i}{N'(c_i)},\quad
         S_i=\ell_1[f_{j+1}Q/(X-c_i)]\ne0 .
\]
Thus \(\Pi_i/p_i=\kappa E(c_i)/S_i\).
When \(s=1\), delete the terminal 1, whose carrier
contribution is zero, and use
\(Q'(c_i)=E(c_i)\widetilde Q'(c_i)\) on all
other receivers, with \(\widetilde Q=Q/E\).
When \(s=0\), retain every receiver and use
\(\widetilde Q=Q\).
The \(3-s\) degree carrier moments give an actual
barycentric numerator of degree at most \(m-5\)
on the \(m-s\) remaining receiving sites.
Consequently there is \(B_j\), \(\deg B_j\le m-5=5-j\),
such that on each of these receivers
\[
 \ell_1[I f_j\,Q/(X-c_i)]+A_0(c_i)=B_j(c_i)S_i .
\]
This conclusion derives from two literal weighted
rows on physical receivers, not an assumed forward
rational profile for higher derivatives.

Subtract \(B_j(X)f_{j+1}\) inside the integral and
move \(A_0(c_i)\) across.
The difference quotient
\((B_j(c_i)-B_j(X))/(X-c_i)\) is polynomial
in \(c_i\) of degree at most \(m-6\).
Thus for \(H_j=I f_j-f_{j+1}B_j\) the values
\[
 \ell_1\left[E H_j\frac{\widetilde Q(X)}{X-c_i}\right]
\]
agree with a polynomial of degree at most \(m-6\)
in \(c_i\). The \(m-s\) cofactor values identify
the higher coefficients exactly: for the monic
\(\widetilde Q\), the coefficient of \(X^k\) in
\((\widetilde Q(X)-\widetilde Q(c))/(X-c)\)
is monic of degree \(m-s-1-k\) in \(c\).
Triangular comparison on the \(m-s\) distinct sites
therefore gives
\[
       \int_0^1 (1-X)^{1+s} H_j(X)\,g(X)\,dX=0
                            \qquad (\deg g\le4-s).
\]
All degrees and cancellations include the final
receiver even when it is not at one.
In the terminal-one case this proves the three
tail-independent systems with \(\deg B_j\le5-j\).
No assumption that the later scalar clocks are
in \([0,1]\) is used.

## A degree contradiction

Each \(H_j\) has degree at most six and vanishes at
the origin. In the space \(X\mathbb R[X]_{\le5}\)
the last moment conditions have rank \(5-s\):
on volume measure with weight \(X(1-X)^{1+s}\),
the Gram on degrees through \(4-s\) is positive
definite. Thus the residual space dimension is
\(1+s\le2\). The three \(H_3,H_4,H_5\) are linearly
dependent. Choose a nontrivial combination
\(\sum_{j=3}^5 \lambda_j H_j=0\).
Put \(f=\sum_{j=3}^5\lambda_j f_j\). It is nonzero
because the \(f_j\) are monic of distinct degrees.
Its primitive is divisible by \(f_4\), since each
right-side \(f_{j+1}B_j\) is divisible by \(f_4\).
Its derivative \(f\) is divisible by \(f_3\).
Consequently \(I f\) has double roots at \(0,e,y\)
and also a root at \(z_1\), seven roots counted with
multiplicity. These clocks are all distinct, but
\(I f\ne0\) and has degree at most six.
This contradiction is independent of the high
tap choices and of all the remaining clock values.

## The nine literal gates in the proposed regular terminal-one chart

The preceding contradiction already excludes the
proposed regular chart. To pin its exact equations,
the [runnable evaluator](gates.py) implements them
separately without assuming any of them is zero.

Fix \(c_*=1\) and a genuine \(R\) scalar numerator
\(\kappa(X-1)\) (the \(k=0\) specialization, necessary
if the proposed \(pCA\) correction kills \(V_9\)).
Write \(\rho_i=R_i/p_i\) on live scalar positions
and scale \(\rho_b=(T_1-T_2)(b)\).
The six full proposed vector rows are
\[
 pA=pT_1,\quad pCA=pT_2+R,\quad
 pC^2A=pT_3+RU,\quad RA=RP,\quad
 pC^3A=pT_4+RV,\quad RCA=RW
\]
with \(U,P\) affine and \(V,W\) quadratic. Diagonal
polynomial arguments \(C\) are implicit.
The two graded target rows are \(pC^4A=pT_5\) and
\(RC^2A=0\) on actual \(\mathcal V_6\).

Use normalized taps \(p_i A_{ij}/p_j\) for a live
ordinary donor \(j\), and successive receiver rows
\(1,C,C^2,\rho,C^3,\rho C\).
At \(b,a\) the available one or two taps determine
\(U,P\); at \(d\) the first three equations
determine three taps to \(a,b,1\).
Interpolate \(V,W\) using their literal receipts
at \(b,a,d\).
The full four late gates are the fourth receipt
\(RA\) at \(d\), the fifth and sixth receipts
\(pC^3A,RCA\) at \(w\), and the sixth receipt
\(RCA\) at \(z_3\). The used partial receiver
matrices are required to be invertible.
The terminal and the other late constraints
are true by the actual construction.

For the graded checks, start at \(z_1\) with
zero tap to the available first receiver \(z_2\);
use the six later receivers to pay the six
global equations. This is a baseline for the
remaining corrections. On each genuine input
\(v_j\) the two residuals are target
\((\ell_1[T_5 f_j],0)\) minus actual readings.
The donor \(z_1\) has seven later receivers
and one additional normalized adjustment, a
unit tap at \(z_2\) compensated on the last six
receivers. Its two-new-row response is a
nonzero two-vector \(\nu\).
All later donors have no such freedom.
Thus the five remaining gates are:
the two residuals on \(v_5\), the two on \(v_4\),
and the cross-product of the residual two-vector
on \(v_3\) with \(\nu\).

These gates are exact for this guarded architecture.
If they all held, adjust that single \(z_1\) tap
to remove both residuals on \(v_3\); the true
through-six missing space on the first eleven
inputs is spanned by \(v_3,v_4,v_5\).
The remaining discrepancies would then land on
the first eleven raw donors through the full
eight-receiver matrix. Everything is strict.
The full and graded changes annihilate actual
through-five inputs, because their imposed vector
differences already annihilate those true inputs
and the same guarded receiver matrices are used.
With local truth retained, \(RA, RCA\), and
\(RC^2A|_{\mathcal V_6}\) would make \(R\) null
through nine by the usual largest-child induction.
Then the six vector and two graded equations
would pay every first-Beta root through eleven.
The degree obstruction proves this system cannot
be satisfied. The evaluator does not treat its
nonzero test-fixture residuals as the proof.

## Exact reproduction

The rational evaluation in [gates.py](gates.py)
uses the same fixed early clocks as the positive
ten-order packet and the nearby rational
\(d=4343/10000\), not its order-ten algebraic
parameters. It independently solves all three
raw rooted grade-six combinations, installs
the candidate literal chronological late taps,
and checks the ordered nine residuals against
the full physical transpose on those vectors.
The prefix moment systems at this fixture
have exact coefficient/augmented ranks
\(3/4,\ 2/3,\ 1/2\).
The proof above, not that evaluation, handles
every real admissible clock and contact.

~~~sh
python3 -B gates.py
sha256sum -c MANIFEST.sha256
~~~

The evaluator depends on the adjacent
three-family-ten and earlier virtual-five
head packets, and uses SymPy for exact rational
rank and value checks. There is no new Lean
claim or ordinary order-twelve stage bound.
