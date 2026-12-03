# Rank-seven exactly-seven chart: repeated six-contrast clocks and numerical zero

Consider an original strictly explicit 25-stage tableau of ordinary
order sixteen over characteristic zero or \(103\).
Use pure ranks at rooted grade (size minus one). Assume
\(f_7=7,\ f_8=10\), exactly seven numerical reflected
quadratic-seed labels, original blind rank \(h=3\), and
six distinct numerical labels of the actual contrast.
Then **all repeated physical contrast cases are impossible**.
The cell with a genuinely unassigned dead physical origin
is also impossible if any true contrast has numerical
forward clock zero. The remaining \(h=3\) six-contrast
case for this argument has an unassigned dead origin and
six all-nonzero numerical contrast clocks.
This does not treat larger blind rank, seven contrasts,
another coefficient domain, or an unrestricted width result.

## 1. A same-clock weight move preserves the original order

Use the original grade-four mask and true quartic pair
\((Q,P)\) of the
[guarded six-contrast transfer](../erk16-width25-seven-seeds-six-contrast-guarded-transfer/README.md).
Write \(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\),
\(d=2N(yb)-y^2b\), \(V=ybQ(y)-dP(y)\), and
\(q(X)=Q(1-X)\). Every true contrast is a live zero-seed row.
The cited proof already covers \(m=15\), so let \(m=14\).
The physical seed/blind/contrast/terminal count leaves at
most seven physical contrast rows. If there is a repeat,
there is just one repeated pair and the roles exhaust all
25 stages.

Set \(W=F_7+CF_7\), \(C=\operatorname{diag}(c)\), and let
\(s\) be the number of original numerical seed labels where
\(Q\ne0\). As in the
[seventh-seven clock span](../erk16-width25-seven-seeds-seventh-seven-blind-outside/README.md),
\(\dim W=8\), its seed trace has rank \(\min(5,s)\), and
its seed kernel is \(W\cap\mathcal H\). Hence \(s\ge5\)
since \(h=3\). Suppose that the two physical contrast
weights of the repeated pair sum to zero. Then at most
five numerical labels have nonzero **net** off-seed
\(yb\) contributions. Any remaining nonzero global pool
would have to be from seed and is a zero of \(Q\),
by the actual weighted relation and the zero signed
\(d\)-pool. There are at most \(7-s\le2\) such labels.
This contradicts the paid minimum of eight nonzero
\(yb\) pools. In particular the two original weights
on the repeated clock have nonzero sum.

Let \(i<j\) be the physical repeated pair. Both rows have
the same full \(E_7\) profiles: they have equal scalar clock,
and true \(F_7\) vanishes on both. Define the invertible
lower-triangular \(S\) to be the identity except that
row \(j\) becomes \(\alpha e_i^{\mathsf T}+(1-\alpha)e_j^{\mathsf T}\),
where \(\alpha=b_i/(b_i+b_j)\).
Put \(A'=SAS^{-1}\), \(b'=S^{-\mathsf T}b\).
The matrix is still strict lower-triangular, \(S\mathbf1=\mathbf1\),
and \(S\) commutes with the clock and fixes \(c\).
For pointwise multiplication, \(S(u\odot v)=Su\odot Sv\)
whenever at least one input has equal \(i,j\) values.
Hence the true tree columns up through grade fifteen
satisfy \(\Phi_\tau(A')=S\Phi_\tau(A)\), by induction
on their unary advances and rooted sums: at a product of
total grade at most fifteen one factor has grade at most
seven, so that exact equality applies. Original size-sixteen
output order and the pure and full ranks under consideration
are preserved, with the scalar evaluations themselves fixed
by \(S\). The reflected seed transforms as \(d'=S^{-\mathsf T}d\)
because \(S\) commutes with the clock, and \(d_i=d_j=0\)
so the seed stays unchanged. On seed rows the original
fit values are unchanged. The new weights are \(b'_i=0\),
\(b'_j=b_i+b_j\), and unchanged elsewhere; the later row
is still a contrast of the same true pair.

If \(i\) is not the physical origin, it now joins the blind
carrier, so \(h'=4\) and the six physical contrasts are
distinct. With \(m=14,h'=4\), the paid seed-only pool bound
gives at least \(m+h'-16=2\) distinct seed roots of \(Q\).
Together with the preserved \(s\ge5\) this gives \(s=5\).
The new tableau lies in the just-cited blind-outside cell
\((m,h',s)=(14,4,5)\), already excluded in both domains.
If \(i\) is the original origin, it has become a dead
zero-seed origin; the later row is a true contrast at the
same numerical forward clock zero. All the six contrast
clocks are then physically distinct. It remains to close
this numerical-zero dead-origin case.

## 2. The original zero-latest scalar endpoint

Assume the physical origin is a dead zero-seed extra row,
and a true contrast has numerical forward clock zero.
The count gives exactly six distinct physical contrasts:
any repeated physical row would exhaust the original count
without the extra dead origin. The genuine \(F_4\) mask
may be supported also at the dead original origin and the
terminal. The forward masks \(X,X^2\) at the first
nonzero contrast \(u\) and \(X(X-u)\) at the next distinct
nonzero contrast kill the earlier zero support (wherever
its physical copies sit), as well as \(u\) for the inner
test. If the physically latest true contrast is nonzero,
its clock is distinct from the first two, and the exact
scalar system of the guarded six-contrast transfer applies
unchanged. All five nonzero clocks are in the contrast
hull; the extra dead origin enters none of its signed
moments.

Otherwise the physically latest contrast has clock zero.
The last two unmasked reverse tests are now the whole
interval tests with \((1-X),(1-X)^2\). At the preceding
contrast \(b\), the true \(Y-1\) mask kills the last
contrast and gives \(I_{b,1}(X(1-X)q)=0\).
Use the original
[paid full-\(E_8\) reverse identity](../erk16-paid-physical-weak-ingress/README.md)
for all of these, with multipliers of degree at most one.
Thus with \(a\) the second nonzero forward contrast we have
\[
\begin{gathered}
 I_{0,u}(Xq)=I_{0,u}(X^2q)=I_{0,1}((1-X)q)
                                =I_{0,1}((1-X)^2q)=0,\\
 I_{0,a}(X(X-u)q)=0,\qquad I_{b,1}(X(1-X)q)=0.
\end{gathered}
\]
The five nonzero numerical clocks avoid one and are distinct.
Let \(Z_5\) be their monic hull. The five genuine moments
with multipliers \(XZ_5X^j\), \(0\le j\le4\), give the
same \(X(1-X)\)-weighted global conditions as in the
guarded six-contrast packet. All these budgets use original
size at most sixteen.

Normalize the two left outer rows by \(u^2,u^3\).
The signed cofactors of the resulting four outer rows have
exact monic polynomial gcd \(u(u-1)^2\), over \(\mathbb Q\)
and \(\mathbb F_{103}\). The replay divides this factor
exactly. Since \(u\ne0,1\), the cofactor vector spans the
true quartic fit line, in both domains and over extensions.
Write \(Z_5=(X-u)Z_4\). The five global moments are a
\(5\)-by-\(5\) Hankel system on the nonzero quartic
coefficient vector of \(Z_4\), whose determinant has degree
25 in the normalized cofactor. The two inner primitives,
as polynomials in their endpoints, have exact factors
\(x^2(x-u)^2\) and \(x^2(x-1)^2\), respectively. The
left factor follows from the two left outer tests and
vanishing integrand at \(0,u\). The right follows from
the two whole interval tests and vanishing integrand at
\(0,1\). Their residual cubics must vanish at the true
roots \(a,b\) of \(Z_4\); the stripped factors are nonzero
there.

For each four-row subset of the Hankel system, take its
signed column cofactors as a polynomial in the endpoint
variable. If the cofactor vector is nonzero at a solution,
it is proportional to the actual hull \(Z_4\); if it
vanishes, both nominal resultant determinants with the
residual cubics vanish anyway. At any solution the
degree-25 Hankel determinant and all ten such resultants
must therefore vanish. The exact univariate gcd of these
eleven polynomials is one over \(\mathbb Q\) and also
directly over \(\mathbb F_{103}\), as the replay checks.
This excludes the zero-latest shape, including every
possible local Hankel rank loss, in both stated domains.

Consequently all original repeated six-label cases and
all dead-origin six-label cases with a true numerical
zero label are excluded in the stated chart. Run the
self-contained exact endpoint replay with Python and
python-flint:

    python3 replay.py
