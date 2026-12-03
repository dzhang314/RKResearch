# Real DIRK14 M6 (1,2): the earlier clean-clock masks cannot pay the fourth primitive

**Exact scope.** Original real ordinary order-14 lower triangular
RK with width 19, full \(E_{11}\), actual \(M_6\) double gain
\(E_7\to E_8\), actual \((k,z)=(1,2)\), live numerical \(q,bw\)
pools, actual nonlocal \(d\), and \(f_5=3\) with \(F_4\not\subset U_f\).
The actual exterior assignment \(j=\deg\Omega=3\) is impossible.
The proof starts from the
[forced clean-clock missing core](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-three-earlier-shared-clean/README.md)
and handles both the one- and two-mask physical alternatives.
In particular the available line may be at the reverse-core
clock, and \(R\) may vanish at an exterior head. There is
no enlargement of this scope to other fourth ranks or
an unrestricted width-19 exclusion.

## 1. The actual causal receiver at the last early sigma mask

Keep the gauge \(X=0\) on all earlier \(\sigma\) masks.
The genuine grade-five band is \(F_5=\mathbb R v+XP_1\);
the available eigenline \(v\) is a nonzero multiple of
\(h_2=Ac^2-c^3/3\), active at the literal first nonzero
clock. The missing line is at \(\sigma\), the clock of
the later clean row \(i\). Let \(s\) be the last earlier
\(\sigma\) mask, a literal raw coordinate with \(b_s=d_s=0\).

If \(v\) has a different clock, there is just one earlier
mask at \(\sigma\) and every \(F_5\)-vector vanishes on \(s\).
Use the physical evaluation \(J_s\) there. If \(v\) is
also at \(\sigma\), there are two earlier masks \(s_1<s=s_2\)
with \(v_{s_1}\ne0\), and the observed unit is not in
their \(v\)-line, so \(v_{s_2}/v_{s_1}\ne1\). Use instead
the actual linear functional
\[
 J_s(Z)=\frac{Z_{s_2}-(v_{s_2}/v_{s_1})Z_{s_1}}
                         {1-v_{s_2}/v_{s_1}} .
\]
This preserves scalar evaluation at \(\sigma\) and kills
\(F_5\), by the literal \(X=0\) gauge on both coordinate
rows. This is a linear combination of actual equations,
not a new RK row. In both cases the original row supports
entering \(J_s A\) are contained in the physical prefix
through \(s\); it follows from the genuine low bands that
\[
 J_s(Ac^j)=\frac{\sigma^{j+1}}{j+1}\quad (0\le j\le4),
                      \qquad J_s(AX)=J_s(Av)=0.       \tag{1}
\]
These are true degree-at-most-four anchored input moments:
the discrepancy of \(Ac^j\) is in \(F_{j+1}\subset F_5\)
when needed, and \(AX,Av\in F_5\).

## 2. At most three effective nonzero donor labels other than sigma

All earlier \(\sigma\)-mask raws have \(X=0\), as does
the literal origin. Any head at \(\sigma\) has its actual
\(d\)-live row(s) later than \(i\); the clean \(i\) and
literal terminal are later than \(s\).

At a clock \(t\ne\theta,\sigma\), the only possible forward
core is the available \(v\). If present it is a literal
singleton mask: \(bv=dv=0\) raw there, the other local
slots are the distinct true clean and/or headed raws
when present, and the full raw trace has dimension
\(\dim U_f|_t+1\) if unheaded formal or headed nonformal,
and \(\dim U_f|_t+2\) if headed formal. An unheaded
nonformal trace is just its local core. In this count,
the clean roles are the literal origin or terminal and,
if \(a\) is present, its headless \(d\)-live representative.
For \(a\), \(d\) kills the local \(U_f\) and \(dv=0\)
raw; on any possible \(d\)-live row the complete local
unit/core profile is the same, so it is one raw.
It is later than \(i\) by the paid \(T(a)\mu_d(a)\ne0\)
and the zero prefix of \(A R_6\). At any headed exterior
block each \(d\)-live raw has \(X=W(t)\), including
\(R(t)=0\): for a formal block this is the clean class
proof; for a nonformal one use \(1_t\in U_f+\mathbb R X\)
and its signed reads. Also \(v=0\) on such raws since
\(dv=0\) off \(\theta\). Their full unit/head/core
profiles are identical, so there is exactly one such
raw by the full raw trace. These counts reserve the
stated slots and give a literal singleton for \(v\)
if it is at such a clock. Its contribution to \(J_s A\)
vanishes by \(J_s(Av)=0\), even if it shares a numerical
clock with a different physical live head.

Thus every proper nonzero effective input clock
outside \(\{\sigma,\theta\}\) can only be one of the
three distinct \(\Omega\)-roots, with actual \(X=W(t)\)
on its unique earlier head. No later assigned
exterior head can have a hidden earlier \(d\)-live
raw here: outside \(\theta,\sigma\) it is the just
proved singleton, and all the earlier \(\sigma\)
mask raws are \(d\)-silent. The possible zero of
\(R\) is included in this argument.

At \(\theta\), on the physical prefix before \(s\),
the true first cut says
\(T(\theta)+U_3(\theta)X+u_E=0\), with
\(u_E|_\theta\) in the local available core (zero
unless \(v\) is at \(\theta\)).
Here \(U_3(\theta)\ne0\) since the true
\(\kappa=L_+(\theta)/T(\theta)\) has
\(\kappa-1\ne0\) by the fixed nonzero \(q_\theta\)
of the clean-clock proof. Thus the \(J_s A\)
aggregate to \(\theta\) has single effective
\(X\)-amplitude
\[
                         X_e=-W(\theta)/(\kappa-1).
\]
Indeed the \(u_E\)-part is killed by \(J_s A\)
using (1) if \(v\) is there. If the earlier
\(\theta\) unit is in the restricted local available
core, both the scalar aggregate and its \(X\)-read
are zero by this same calculation. Otherwise the
\(\theta\) prefix detector is already active before
\(s\): in that quotient \([1]\ne0\) and
\([X]\ne0\) by the true first cut.

If all three earlier assigned exterior heads and
this \(\theta\) detector were already before \(s\),
then \(A e_s\in F_7=U_f+wP_3\) would have zero
head polynomial. Its actual zeros before \(s\)
give three distinct localized \(d\)-head zeros
and one true \(\theta\)-quotient zero (there
\([w]=[X]\ne0\)). The polynomial has degree
at most three. Thus \(A e_s\in U_f\).
If \(v\) has a different clock, its earliest
nonzero row is before \(s\), so this remaining
component is zero by triangularity. If \(v\)
is also at \(\sigma\), the only other local
core axis is the earlier mask \(s_1\); its
entry is zero by triangularity as well.
Consequently \(A e_s\in\mathbb R e_s\).

This would delete an actual zero-weight coordinate
without changing any rooted order condition:
the coordinate deletion \(\pi\) commutes with
all componentwise products, sends the unit to
the retained unit, and satisfies
\(\pi A=\bar A\pi,\ b=\bar b\pi\) because the
removed column is zero outside its own row and
\(b_s=0\). Induction on tree size transports
every elementary weight exactly to the lower
triangular principal minor. The
[unconditional real width-19 floor](../../lean/DIRK-ORDER-FOURTEEN.md)
excludes the resulting ordinary 18-stage order-14
tableau. Therefore at most three of the four
potential effective donor labels \(\Omega^{-1}(0)\)
and \(\theta\) can contribute to (1) at this prefix.

## 3. The actual padded cardinal integral cannot vanish

Pad the effective donor set to any three of these
four labels, assigning coefficient zero to an
absent donor. Its three labels are nonzero and
distinct from each other and \(\sigma\): the
previous fixed gates give \(O(0),O(\sigma),O(\theta)\ne0\)
for \(O=\alpha\Omega\), and \(\theta,\sigma\) are
distinct proper clocks. Let \(\mathcal L\) be the
polynomial of degree at most four with prescribed
values zero at 0 and \(\sigma\), value \(W(t)\)
at the chosen exterior donors, and value \(X_e\)
at \(\theta\) if chosen. Equations (1) give
\[
                          0=J_s(AX)=I\mathcal L(\sigma).
\]
Here all physical input reads at the chosen clocks
were kept; only unavailable donor slots have zero
coefficients. This comparison uses the scalar
polynomial degree at most four, not a wished-for
higher stage order at a literal ghost.

There are just two fixed algebraic tests.
If all three donors are exterior, interpolate
\(W\) and correct its values at 0 and \(\sigma\)
with the degree-four cardinals in
\(0,\sigma,\Omega^{-1}(0)\). Its anchored integral
at \(\sigma\) is nonzero at all the fixed assignments.
This formula uses \(\Omega\) coefficients, without
solving for its three real roots.

If \(\theta\) is chosen, the two exterior donors
are the roots of the monic quadratic synthetic
quotient \(Q_\eta=(\Omega(x)-\Omega(\eta))/(x-\eta)\),
where \(\eta\) is the omitted actual root of
\(\Omega\). Put \(D_\eta=x(x-\sigma)(x-\theta)Q_\eta\).
At \(\eta\) the required interpolation is
\[
 \mathcal L=W-W(0)\ell_0-W(\sigma)\ell_\sigma
                       +(X_e-W(\theta))\ell_\theta,\qquad
 \ell_t(x)=\frac{D_\eta(x)}{(x-t)D_\eta'(t)}.
\]
All of \(D_\eta'(0),D_\eta'(\sigma),D_\eta'(\theta)\)
are nonzero for actual allowed \(\eta\).
Multiply the anchored integral by their product
to get a polynomial of degree at most six in
\(\eta\); the divisions by \(x-t\) are exact before
evaluation. It is coprime to the fixed monic
\(\Omega\) at every checked assignment and place.
Since \(\Omega\) is monic and its actual leading
normalization has a fixed unit, a shared root of
the original two polynomials would have finite
reduction at an extended place, contradicting
the unit gcd there. The all-exterior nonzero test
lifts by fixed denominators in the same way.
Both alternatives contradict (1). This completes
the actual \(j=3\) branch.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Both stdlib modes use four complete split primes
and all 30 fixed proper pairs, including the unit
check of \(\kappa-1\), the actual cubic normalization
and forbidden site guards. Standard constructs the
cleared polynomial by formal coefficient products
and Euclidean gcd. Direct constructs scalar cardinals
at seven legal parameter values, integrates their
literal polynomial sums, and reconstructs the
degree-at-most-six polynomial by Vandermonde;
its companion multiplication determinant is the
independent unit check. Floor source pins are
verified without a compiler; no new Lean run or
unrestricted stage-count statement is asserted.
