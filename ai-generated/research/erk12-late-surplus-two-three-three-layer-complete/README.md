# No three-layer forward core in the late-surplus two/three chart

**Theorem.** In the real strictly explicit nineteen-stage order-twelve
aligned full-spread one-adjoint-escape late-surplus chart with head
pair \((2,3)\), the three-layer forward alternative
\(U=d\mathcal P_4(C)\) is impossible. There is no sign, singleton,
third-stage-clock, marker-sharing, or chronological assumption in
addition to those chart hypotheses. In this \((2,3)\) chart the
two-layer alternative is the remaining problem. This is not an
unrestricted width-nineteen exclusion.

The decisive comparison is between a forward clock set and an
independently measured backward weight ratio. The forward analysis
prescribes seven of eleven clean clocks, including the origin.
The four remaining are the roots of a quartic in a one-parameter
family. The first backward clock and its double permit only twenty
choices in this family. None allows the repeated value of a certain
scalar ratio which the first backward stages require.

## 1. Identify all eleven clean labels and the quartic family

Use the [original through-twelve result](../erk12-three-layer-sixty-prefixes-and-twelfth-clean/README.md).
The actual affine marker \(Q\) is nonconstant, is coprime to the
fixed \(F=X(132X^5-330X^4+300X^3-120X^2+20X-1)\), and satisfies
\[
            F(c)=e_{19}+u_0+\omega Q(c),\qquad u_0\in U.
\]
There are five dirty indicator blocks at distinct clocks.
The head \(\omega\) is constant on each dirty block by \(d\omega\in U\).
At a nonterminal clean row its value is \(F(c)/Q(c)\); its
denominator cannot be zero. At the literal terminal it is zero.
The compensated ordinary score \(B=b+2h\), in the original
single-clock normalization, is itself supported on clean rows:
\(B\odot d=0\) in the [clean-carrier proof, §1](../erk12-nineteen-late-surplus-two-three-clean-carrier/README.md).
Its clock pools equal those of \(b\), since the clock-local \(h\)
annihilates constants. Both rows give \(1/42\) at the literal terminal.

Use the [nonneutral Cauchy identities](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md)
as earned at the actual late ranks in the
[reciprocal inlet](../erk12-nineteen-late-surplus-three-adjoint-inlet/README.md).
Take the true backward head \(g\), the nonzero coupling
\(T\) of degree at most two, and
\(K=\langle h,Z_\mathrm{back}\rangle\), the two invariant
localized backward directions. Let \(G\) be the monic product
of the fixed zeros of \(TQ\). The effective labels, where
\(\omega^\xi\notin U^\xi\), have monic hull \(N\), degree
\(11-\deg G\); \(G(0)=0\). The labels with the constant independent
of \(U,\omega\) are precisely the roots of \(G\) and the terminal
clock \(1\).

A nonfixed nonterminal clean is effective, because its head is
nonzero. Conversely an effective label needs such a clean at that
clock: on dirty-only fibres the head lies in the local indicator,
at a fixed clean it is zero, and the terminal itself has zero head.
Every fixed nonterminal clean makes the constant independent there.
Conversely every root of \(G\) must host a clean, since on a
dirty-only fibre the constant is the indicator (and an unoccupied
fibre cannot have independent constant). Thus
\[
                 H\coloneqq G N
\]
is **exactly** the monic product of the eleven distinct nonterminal
clean labels. This allows an additional nonterminal clean at clock
1; the literal terminal is counted separately until this possibility
is resolved by the certificate.

Write \(\mu\) for the Cauchy row of the ordinary pools with the
literal terminal removed and \(L/F\) for the corresponding
terminal-removed seven-point Lobatto Cauchy row. The polynomial \(L\)
can be computed without algebraic Lobatto nodes:
\[
 L(X)=\int_0^1\frac{F(X)-F(z)}{X-z}\,dz
                  -\frac{F(X)-F(1)}{42(X-1)} .
\]
This is just Lobatto exactness on a polynomial in \(z\) of degree
five. The actual Cauchy identity gives, for some \(\nu\ne0\),
\[
           \mu=\frac{L}{F}+\frac{\nu TQ^2}{FH}.
\]
Since \(H\mu\) is a polynomial, \(LH+\nu TQ^2=0\bmod F\).
In particular, for any nonzero scalar multiple \(Q_*\) of \(Q\),
the remainder of \(-LH Q_*^{-2}\bmod F\) is a scalar multiple
\(T_*\) of the genuine \(T\); it has degree at most two. Inversion
modulo \(F\) is legitimate by the established coprimality.

Let \(E\) be the monic product of the seven known physical clean
labels: \(0\) and the six at stages \(5,7,9,10,11,12\).
In \(H=E D\) the unknown \(D\) is monic of degree four. The
coefficients of degrees three, four and five of the preceding
remainder must vanish. These are three linear conditions on the
four free coefficients of \(D\).

## 2. The original backward measurements require two equal ratios

Let \(u\) be the *forward* clock of the first measured backward
half-clock; the double is therefore \(v=2u-1\ne u\). Both are
nonterminal clean labels: the established first measurements have
\(B\ne0\). Let \(a,b'\) be the forward clocks of the first two distinct
new nonzero \(B\,Y(Y-1)(Y-2)\) readings, with \(Y=(1-C)/(1-u)\).
They differ from each other, \(u,v\), and the terminal clock.
They too have \(B\ne0\), and a later new scored label exists after
\(b'\) in reverse physical order. The
[three actual measurements](../erk12-nineteen-late-surplus-three-adjoint-inlet/README.md)
give, at the specified original rows of labels \(j=u,a,b'\),
the **same normalization**
\[
                g_j/B_j=\gamma(Y_j),\qquad
                \gamma(X)=X^2(X-2)/4 .
\]
In particular \(\gamma(1)=-1/4\) at the half. This statement does
not extend a first measurement to an entire repeated fibre.

At least two of \(u,a,b'\) lie off the single support clock of
\(h\). All three are off the doubled clock of \(Z_\mathrm{back}\).
At any such unexceptional measurement \(b_j=B_j\) and the original
pointwise identity
\(\operatorname{diag}(b)\omega=gT(C)\bmod K\) has no correction.
A common nonzero change of normalization of \(g,T,Q\) is harmless.
Whenever the eligible fixed evaluations are nonzero, **at least two
distinct labels must therefore have the same nonzero value** of
\[
                 \frac{(1-j)^2(v-j)\,T_*(j)\,Q_*(j)}{F(j)}.        \tag{1}
\]
This follows from \(\omega_j=F(j)/Q(j)\) and the cubic \(\gamma\),
not from assuming that the pooled backward ratio equals its first
individual value.

A fixed forward origin cannot remove one of these two measurements.
If a clock other than the support clocks of \(K\) has two nonterminal
clean occurrences, their coordinate difference annihilates \(E_6\):
both have the same \(c,d,\omega\). Being supported on one clock, the
difference lies in \(K\), a contradiction. Thus, if zero were an
unexceptional measurement, it would be the literal forward origin,
last in reverse order. But each of the three measurements precedes
a further new score. The possible fixed nonzero midpoint needs a
separate argument in §4.

## 3. A degree-preserving finite clock calculation

The first-four theorem places the normalized second clean clock
in the irreducible field of \(H_{228}\). Choose its simple place
\(r=898\bmod2011\). As in the [through-twelve proof](../erk12-three-layer-sixty-prefixes-and-twelfth-clean/README.md),
replay the complete \(s,x,t\) fibres at this place. The normalized
\(s\) alternatives are 1409 and 1587; only \(s=1409,x=1305,t=1576\)
survives. The two roots for original 11 and 12 reduce to 32 and
1292 in either order. All actual roots are integral successively
because the relevant leading coefficients are units, with the
whole fibre checked. Thus the known *physical* roots of \(E\)
are \(0,1576,1515,440,1438,157,1060\). No two form a doubling pair.

Choose \(Q_*(X)=(r-X/t)R F(t)+(X/t-1)F(tr)\), a nonzero multiple
of the physical marker. The three linear equations in §1 solve for
coefficients of degrees \(0,1,2\) of the quartic: their determinant
is a unit at this place. The family \(D=D_0+kD_1\), with \(k\)
the cubic coefficient, and its coupled \(T_*=T_0+kT_1\), reduce to
\[
\begin{array}{c|l}
D_0&X^4+249X^2+1565X+793\\
D_1&X^3+1358X^2+410X+1585\\
T_0&863X^2+679X\\
T_1&2003X^2+883X .
\end{array}
\]
In particular \(D_0,D_1\) have no common root. The required half
and double now leave at most twenty choices:

* If one is a known root of \(E\), the other is fixed by doubling
  or halving. Substituting that value in \(D\) gives \(k\) with a
  unit denominator, for each of the fourteen possibilities.
* If both are unknown, their equations in \(D\) imply
\[
 \frac{D_0(U)D_1(2U-1)-D_1(U)D_0(2U-1)}{U-1}=0,\qquad U=u .
\]
The division removes only \(u=1\), impossible for a nonzero
reflected half. The resulting degree-six polynomial has unit
leading coefficient (indeed \(-8\)), distinct roots at the place,
and no common root with \(D_1\). At each root \(k=-D_0(u)/D_1(u)\).

This first proves that all needed unknowns are algebraic. The
listed checks then prove that \(u,k\) are integral along any
extension of the chosen place. The four roots of their monic
quartic are integral as well. No original real tableau coefficient
without such an algebraic argument is reduced modulo a prime.

For each of the fourteen fixed cases the unknown quartic has one
known root, so extension degree six suffices to split the remaining
cubic. For a sextic root of residual degree \(d\), extension degree
\(2d\) suffices because \(u,2u-1\) are already two known quartic
roots. The exact replay constructs all these splitting fields and
all eleven labels of every grid, not just rational points at the
prime. All twenty grids have eleven distinct residual labels and
none includes 1. Thus unequal original labels cannot merge here.
Except for \(0\), the only fixed coincidence anywhere in these
grids is the midpoint \(u=1/2\) in the single case \(v=0\).
In each grid the nine eligible ratios (1), omitting \(0,v\) and
the midpoint in that one case, are nonzero and **pairwise distinct**.

For \(v\ne0\), the two required unexceptional measurements are
eligible, contradicting (1). In particular a nonzero original \(v\)
cannot reduce to zero: the fixed root 0 of \(H\) is simple in the
entire residual grid.

## 4. The doubled forward-origin exception has no spare invariant row

Suppose \(v=0,\ u=1/2\); the half itself now has \(F(u)=0\), so
it would be incorrect to compare its ratio. At the first measured
double \(B=g\ne0\), so this is a clean occurrence of the forward
zero **distinct from the literal origin**. At the exceptional
repeated double the measured \((B,g)\) is independent of the
first pair; both rows precede the subsequent two new measurements
in reverse order. If this second occurrence is clean, the origin
and two measured clean zero stages have equal \(E_6\) readings.
Their two independent coordinate differences lie in \(K\).
If the second is dirty, \(B=0\) there, so independence gives
\(g\ne0\). The actual row \(g\in\operatorname{Ann} E_6\) annihilates
the indicator of the dirty zero block. There must therefore be
another dirty zero occurrence. The dirty pair contributes one
coordinate difference to \(K\) (the head is constant on the block),
and the two clean zero stages give a second, independent difference.

In either case both dimensions of \(K\) are supported at the
forward origin. Hence the actual two new measurements \(a,b'\)
are unexceptional. They are neither zero nor the half nor the
double nor the terminal clock. The same exhaustive grid calculation
makes their two nonzero ratios distinct, whereas (1) requires them
equal. This excludes the last case and proves the theorem.

The checker runs its pinned through-twelve prerequisite, reconstructs
the new \(2011\)-adic fibre, and verifies all 20 grids with
python-flint. This is a chart-level mathematical and exact-arithmetic
proof, not a native Lean theorem or a change in the unrestricted
real ERK12 interval.
