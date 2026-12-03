# The seventh-seven exactly-seven chart: a blind direction outside the clock span

Consider a strictly explicit original 25-stage tableau of ordinary
order sixteen with pure ranks \(f_7=7,\ f_8=10\), and exactly
seven numerical reflected quadratic-seed labels. Work over
a field with \(16!\ne0\), and write \(c=A\mathbf1,\ y=1-c\),
\(C=\operatorname{diag}(c)\), \(d=2A^{\mathsf T}(yb)-y^2b\).
Grades are rooted size minus one. Let \(m\) be the number of
physical seed rows, \(\mathcal H\) the original compensated
nonorigin blind carrier, and \(h=\dim\mathcal H\).

Suppose \(\mathcal H\) is **not** contained in
\(W=F_7+CF_7\). Then the original live zero-seed nonunit
clocks are distinct and lie on the fixed Jacobi grid,
apart from a possible physical origin. The physical
origin cannot be dead zero-seed. The resulting chart
is impossible in characteristic zero or \(103\).
The five-contrast subcase is already excluded in every
paid field. This leaves \(\mathcal H\subseteq W\) separate
and asserts no unconditional width-25 exclusion.

## 1. One blind direction fills the fibre kernel

By the [lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md),
\(f_5=5,f_6=6\), the original terminal \(t\) is live with
\(d_t=0,c_t=1\), and \(E_8^\perp=dK[Y]_{\le5}(y)\).
The fifth fit is positive at \(f_7=7\) by the same
census. It has rank two and a true quartic/tertiary
base pair \((Q,P)\) with its original first clock mark.
The original \(F_6=F_5+CF_5\) and \(F_7=F_6+CF_6\)
equalities follow from the paid outgoing gains and
their single true pure increments. Also
\(\mathcal H\subseteq F_8\).

The seven independent signed fibre rows \(d_{[a]}\),
supported exactly on the physical seed fibre at \(a\),
kill \(E_7\) by the degree-six Lagrange test at size
\(7+6+3=16\). Call their joint map \(\Theta\).
As in the [seventh-eight fixed-grid proof](../erk16-width25-seven-seeds-eighth-trace-grid/README.md),
the full original annihilator and the zero seed pools
give rank one for \(\Theta\) on \(F_8\).
Thus \(F_8\cap\ker\Theta\) has dimension nine and
contains \(W\) and \(\mathcal H\).
The new dimension of \(W\) beyond \(F_7\) is exactly
one: noninvariance of \(F_7\) follows by the
[paid outgoing gain](../erk-native-paid-forward-primitives-and-hermite/README.md),
and the map induced by \(C\) from \(F_7/F_6\) onto
\(W/F_7\) is well-defined and surjective, since
\(CF_6\subseteq F_7\). Hence \(\dim W=8\).
The stated blind direction outside \(W\) makes
\[
                           F_8\cap\ker\Theta=W+\mathcal H.    \tag{1}
\]

Every vector in \(W\) vanishes at all live zero-seed
rows, since the original product with an axis in
\(E_8\) gives that vanishing for \(F_7\).
Vectors in \(\mathcal H\) vanish at all live zero-seed
**nonunit** rows, by their original support. No such
claim is made at the terminal for \(\mathcal H\).
For each \(d_i=0\), take the genuine scalar
decomposition \(e_i=p_i(c)+g_i\) at grade eight.
Both the axis and its scalar model are in \(\ker\Theta\)
by support and zero seed pools. So (1) forces
\(g_i(j)=0\) at each live zero-seed nonunit stage \(j\).
Consequently \(p_i(c_j)=\delta_{ij}\) there. This makes
the nonunit clocks physically distinct; a nonorigin
one cannot have \(c_j=0\), since its model is anchored
by its actual value at the origin.

For the original terminal, \(p_t(0)=0\) and its first
eight ordinary probes are \(b_t\ne0\); the pure correction
again has zero output for all those probes, without
assuming it vanishes at the terminal. Differences
give the same Jacobi model \(p_t= \kappa X D(X)\),
with \(\kappa\ne0\), where \(D\) is the monic degree-seven
polynomial for weight \(X(1-X)\).
Thus the nonorigin live zero-seed nonunit clocks
are all internal Jacobi roots. This uses only the
[pinned paid beta Gram and grid](../erk16-paid-reflected-rank-one-quotient-grid/README.md)
and the original axis model \(p_t=0\) at each such
physical row.

If the original origin were dead zero-seed, then its
degree-eight scalar model would be the shifted
Legendre polynomial \(L_8\) normalized at zero, by
its anchor and eight zero ordinary probes. In this
case any true contrast is a live zero-seed nonorigin
nonunit row. Its clock is simultaneously a root
of \(D\) and of \(L_8\) by (1).
This is impossible over a paid field. Indeed integration
by parts shows that \(L_8'\) is proportional to \(D\).
The shifted Legendre equation is
\[
              X(1-X)L_8''+(1-2X)L_8'+72L_8=0 .
\]
For instance it follows coefficientwise from the
Rodrigues coefficients
\((-1)^j\binom8j\binom{8+j}j\); their displayed
differential recurrence is
\((j+1)^2 a_{j+1}+(72-j(j+1))a_j=0\).
At a common internal root of \(L_8,L_8'\), the equation
and its successive derivatives force all derivatives
through degree eight to vanish. The leading derivative
is a nonzero paid unit, contradiction. The endpoints
cannot be common roots because \(L_8\) has unit values
there. Thus the asserted dead original origin is
not possible.

## 2. Exact scope and the old scalar tests

For clarity, the blind-outside hypothesis gives exactly
the parameter alternatives
\[
  (m,h,s)=(14,4,5)\quad\hbox{or}\quad(14,5,4),
           \qquad s=|\{a\in S:Q(a)\ne0\}|.
\]
Indeed the original seed restriction of \(W\) is
\(Q\) times the evaluations of degrees at most
four, by the two true single advances and one
more \(C\)-mark. Its numerical rank, equally its
physical rank, is \(\min(5,s)\).
Since \(W\) vanishes at every live zero-seed stage,
its seed-restriction kernel is \(W\cap\mathcal H\).
Thus \(8-\min(5,s)<h\). The true contrast has at
least five numerical labels, so \(m\ge14\) and
\(m+h+5+1\le25\) give \(h\le5\).
At least eight nonzero \(yb\) pools and at most
\(24-m-h\) off-seed \(yb\) contributors imply at
least \(m+h-16\) common seed-only zero roots of
the true \(Q,P\), by zero signed \(d\) pools.
Therefore \(s\le23-m-h\). The two alternatives
follow without a zero-partner assumption.

Both alternatives have at most six true contrasts
by the physical count. These are distinct nonunit
live zero-seed clocks, so all are on the earned
Jacobi grid except the possible true origin.
If that origin is outside contrast, \(Q(1)=0\)
by the pure seed origin, or by the live original
origin's zero contrast value. A dead zero-seed
origin was excluded above. The exact monic
contrast hull and its genuine moment run therefore
give the same \(Q_0\) factor as in Section 2 of
the [fixed-grid proof](../erk16-width25-seven-seeds-eighth-trace-grid/README.md).
Its three reverse tests use only the true grade-eight
cover and degree-\((4,3)\) fit, as here.
For five labels the pinned fixed-grid scalar exit
holds in every paid field. For six labels Section 3
of that proof excludes both origin cases with
only the three reverse stops, in characteristic
zero and \(103\). No forward leakage hypothesis or
refund to grade seven is needed.

This is a written transfer with no new numerical replay
or compiled Lean endpoint. When the blind carrier lies
inside \(W\), the remaining one-dimensional part of
\(F_8\cap\ker\Theta\) is not controlled by this proof.
