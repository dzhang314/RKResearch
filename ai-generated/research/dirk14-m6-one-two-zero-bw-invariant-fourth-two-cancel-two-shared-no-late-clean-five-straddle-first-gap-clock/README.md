# Real DIRK14 M6 (1,2): the first actual d-live straddle gap lies on a nonzero cubic clock locus

**Exact scope.** Use the original real order-14 width-19
ordinary-zero nonproper class-head straddle of the
[finite clean-four opening](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-clean-five-straddle-finite-opening/README.md),
with its full \(E_{11}\), \(h=e=2\), actual mismatch
and no-late guards and literal \(p<i_2<j<i_3=15\).
Let \(a,b,c,r\) be the first four genuine proper
reflected rows, \(s\) the fifth actual weighted proper,
and use their actual \(D_a=e=a^3/6,D_b=X,D_c=Y_*,D_r=Z\).
The first **actual** d-live nonordinary raw strictly
between \(r\) and \(s\) in reflected chronology has
its clock among at most three roots determined by the
opening, proved by a nonidentity at the fixed label
\(a\). That raw may be the \(\theta\) copy or a distinct
outside head. This does not by itself classify a
second such raw, or eliminate the straddle,
signed ordinary-live pairs, or any unrestricted width.

## 1. An original killed-donor polynomial

The pinned straddle source pays an actual nonzero
\(d^\sharp_j\), so there is such a first signed gap
raw (ignoring zero cubic masks). All original
ordinary support up to it in reverse consists of
the literal terminal at reflected zero and \(a,b,c,r\).
For a real variable \(x\), define \(g_t(x)\), \(t=a,b,c,r\),
by the fixed moment matrix
\[
   \left(\sum t^k g_t(x)\right)_{k=1}^4
          =(0,1,L_4(x),L_5(x)).
\]
It is the ordinary Vandermonde times the nonzero
node factors. It gives \(g_t\) of degree at most
two. At the clock \(\xi\) of the actual first d-live
gap raw, the \(g_t(\xi)\) are its true proper
weighted outgoing column taps divided by its
nonzero \(d^\sharp\): original \(b=0\) there and
the first four scalar moment discrepancies are
the charged ones, without a local \(\ell\) term.
Earlier unweighted d-silent raws and the literal
zero-clock terminal add nothing to the following
signed contraction.

Use the genuine measurements
\(Nd^\sharp=d^\sharp H\) and
\(N(yd^\sharp)=d^\sharp K_1\).
The input \((y-\xi)d^\sharp\) kills the gap raw's
own diagonal donor, and there is no preceding
d-live extra. Thus its actual equation is
\[
       G(\xi)=0,\quad
       G(x)=K_1(x)-x H(x)-\sum_{t=a,b,c,r}g_t(x)D_t(t-x).
\]
Here \(G\) has degree at most three. No evaluation
division by \(\xi\) or by \(\xi-t\) has been made
and no local component is erased in an \(M_6\) read.
Both signed comparators used are in actual \(M_4,M_5\).

## 2. The original nonidentity at a fixed measured label

At the first true proper \(a\),
\(K_1(a)=a^2/2\) and \(H(a)=a/2\), while
\(L_4(a)=3a/2,\ L_5(a)=9a^2/5\).
Therefore \(G(a)=0\) would force
\[
       (b-a)g_b(a)X+(c-a)g_c(a)Y_*+(r-a)g_r(a)Z=0 .
\]
All multipliers here are **fixed** coefficients
of the four true distinct proper nodes; this is
a polynomial nonidentity test, not a claim there
is a ghost at \(a\). The exact replay proves
\((r-a)g_r(a)\ne0\) for every ordered placement.
Consequently this assumption gives
\(Z=A X+B Y_*\) with fixed \(A,B\).

Substitute this homogeneous linear expression
into the actual fourth polynomials \(P_4(Z)\)
and \(L(Z)=Q_4(Z)-rP_4(Z)\) of the parent.
Call the resulting bivariate polynomials \(Q,L'\).
Both must vanish together with the original
third polynomial \(P(X,Y_*)\).
The parent's moment construction gives
\[
 \deg_X P,\deg_{Y_*}P\le2,\quad \deg_{\rm tot}P\le3,
 \qquad
 \deg_X Q,\deg_{Y_*}Q,\deg_X L',\deg_{Y_*}L'\le3,
 \quad \deg_{\rm tot}Q,\deg_{\rm tot}L'\le4 .
\]
For clarity, the scaled fourth ordinary tap has
constant \(XY_*q_t\) and slope \(B_t^1\) of
bidegree at most \((1,1)\). After \(Z=A X+B Y_*\)
this tap has total degree at most three.
Multiplying by the signed donors \(e,X,Y_*,Z\)
raises total degree by at most one. The scaled
targets \(Y_*h(r)Z,\ XY_*K_1(r)Z\) satisfy exactly
these same total and separate degree caps.
At \((X,Y_*)=(0,0)\) all scalar tap slope terms
and both scaled comparator expressions
\(XY_*L_5,XY_*K_1\) have zero constant.
Thus \(P\in(X,Y_*)\), and \(Q,L'\in(X,Y_*)^2\).
These are formal polynomial statements; \(X=0\)
is never used as an actual tableau.

Use the padded \(2,3\) resultants in \(Y_*\),
\(R_Q=\operatorname{Res}(P,Q)\), \(R_L=\operatorname{Res}(P,L')\).
Both have degree in \(X\) at most ten over the
**original characteristic-zero field**, as follows.
In each padded determinant replace \(Y_*=X t\).
The determinant scales by \(X^6\) even with
padding: the sum of the five column exponents is
\(4+3+2+1+0=10\), and the three \(P\) and two \(Q\)
row shifts sum to \(2+1+0+1+0=4\).
The determinant after substitution has degree at
most \(3\cdot3+2\cdot4=17\).
Its top-degree coefficient would be the determinant
built from the top \(X^3\) coefficient of
\(P(X,Xt)\) and \(X^4\) coefficient of \(Q(X,Xt)\)
(or \(L'\)). Both these top polynomials in \(t\)
vanish at \(t=0\) because their original \(X\)
degree bounds are two and three.
Their padded determinant is zero, so the
substituted degree is at most sixteen, and the
original resultant degree is at most ten.

Both original resultants are exactly divisible
by \(X^2\) before any arithmetic reduction.
The checked fixed derivative \(P_{Y_*}(0,0)\ne0\)
allows the exact common evaluation
\(Y_*=-P_X(0,0)X/P_{Y_*}(0,0)\) modulo \(X^2\).
Then \(P,Q,L'\) all vanish at that evaluation in
the ring \(K[X]/(X^2)\).
The evaluation column of each padded Sylvester
has a last entry \(1\), hence is unimodular,
so its determinant vanishes modulo \(X^2\).
This proves the promised original polynomial
factor, not a modular inference. Since actual
\(X=D_b\ne0\), the two reduced resultants
\(R_Q/X^2,R_L/X^2\) must both vanish at it.

## 3. Complete degree-eight exclusion in the original fixed field

At each of \(1237,202751,202987\) the normalized
fixed six-root polynomial splits fully into
distinct nonzero values, as previously.
All 360 ordered fourth placements check the
linear multiplier and origin derivative guards,
both resulting degree-eight leading coefficients,
and the nonzero Sylvester resultant of the
two reduced degree-eight polynomials.
Because the original degree caps and exact
removed \(X^2\) factors are paid in §2,
the padded determinants reduce to the tested
nonzero values at all places of the fixed
splitting field above these primes. Hence no
actual nonzero \(X\) is a common root.
No tableau coefficient has been reduced or
assumed integral. It follows that \(G(a)\ne0\)
for every genuine opening, and hence the first
signed gap clock lies on the claimed nonzero
cubic (or lower-degree) locus.

Standard mode builds sparse bivariate polynomials
and their resultants by FLINT, including both
degrees before doing univariate elimination.
Direct mode uses independent guarded Gaussian
moment solves in a standard-library coefficient
ring, padded five-row subset determinants
at eleven fixed \(X\) probes, exact polynomial
interpolation of the degree-at-most-ten
resultants, and a univariate Euclidean
resultant. Both match the same receipts.
The bounded polynomial reconstruction is
solely at fixed finite-field probes and never
interpolates an unknown tableau root.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Standard mode requires python-flint; direct mode's new
proof arithmetic uses only Python's standard library.
Both replay the original finite-opening parent.
No compiler is used.
