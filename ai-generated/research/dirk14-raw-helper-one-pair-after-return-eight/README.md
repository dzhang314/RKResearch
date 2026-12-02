# Eight true rows with the one-pair helper moved after the trap return

This is a positive **literal eight-row reverse prefix**,
not a signed scalar attachment or an order claim.
It retains two independent low numerators but moves the
one genuine weight-zero helper **after** the live trap
return and five completed proper groups. The previous
[early-helper cap](../dirk14-raw-helper-one-pair-two-numerators-seventh-cap/README.md)
does not apply. The literal chronology is
\[
       0,\ 1,\ \tfrac12,\ -\tfrac12,\ 1,\ -1,\
                    z=-w/4,\quad w=\sqrt2 .
\]
The two physical trap rows have equal nonzero signed
weights and distinct original \(g,H\) inputs. The last
row's weight is zero, \(H_w=1\), and its genuine self
entry is nonzero. All clocks are separated except for
the named trap pair. The conjugate embedding also works.

## Actual independent output directions

Use \(X=\eta Y,\ \eta=1/4\) and true reverse raw action
\(\mathcal M=N^\top\). The intended one-pair
origin-zero pooled numerator budgets in grades
\(10,9,8\) are respectively 1,2,3, as in the
[two-numerator six](../dirk14-raw-helper-one-pair-two-numerators-six/README.md).
The point of the present local test is to pay those
actual scalar/direct/shifted outputs at the original
physical rows.

Put \(\phi(Y)=2+Y\) and choose the shadow scalar
shape \(p=\kappa Y\), where \(\kappa\ne0\) is set
by the true first-proper height
\(h_r=r^3/[36(r-1)]\), \(r=1/2\).
Use actual proper heights
\[
                h(y)=\frac{p(y)\phi(y)}{y-w}.
\]
The first trap has height zero and its true return
has height \(2h(1)\). The actual adjusted third
ratio \(\ell=L/\phi\) uses
\(\ell(r)=3(r-1)(r-2)\) and, at \(u=-1/2\), the true
\(P_2+g\) causal comparison
\[
 \ell(u)=6(1-r)(1-u)-u^3(2r-u)/(12h(u)).
\]
The exact two ratios differ, so \(L,\phi\) are
independent affine numerators. The actual
\(J_3=D_3/\eta^4-3G/2=H\ell(Y)\) is checked against
the original raw third outputs. In particular
\(J_3-\ell(w)H\) is zero at the helper and is a
nonzero multiple of the actual shadow input
\(bp(Y)-6p(1)G\) on its earlier weighted slots.
No raw helper weight is divided out.

## Genuine scalar reconstruction

Use original scalar targets on \(\mathcal M(bf)\)
from \(Jf\), the actual trapezoid vertical
\[
           \mathcal E(f)=6((f(0)+f(1))/2-Jf(1)),
\]
and the three numerator polynomials for \(Y^3,Y^4,Y^5\).
The latter are defined from \(\ell\) and the true
degree-four and degree-five donor hulls:
\[
 M_4=Y(Y-1)(Y-r)(Y-u),\qquad
 M_5=Y(Y-1)(Y+1)(Y^2-1/4).
\]
At the first three completed proper sites,
\(M_4\) gives the original normalized numerator
\(-(y-w)JM_4(y)/p(y)\); at the first four,
\(M_5\) gives \(-(y-w)JM_5(y)/p(y)\).
These are respectively a three-point quadratic
and a four-point cubic interpolation.
At the already returned trap the two opposite
\(g\) contributions are handled literally and its
effective pool is \(h(1)\), not its individual
return height \(2h(1)\). Earlier actual rows use
\(P_2+g,P_3+g,P_4+g\) as their donor budgets grow.
The newer proper \(z\) uses the actual \(P_5+g\)
square. The final helper uses the same scalar
weighted donor square on the seven earlier physical
columns, targeting zero weight primitives,
the actual scalar numerator ratios at \(w\), and
\(g\) output 1, with no scalar self contribution.

## Why the independent unshifted H condition fits

The shadow input and its shifted input have
degree-one and degree-two scalar representatives
(up to their actual trap \(G\) terms). Their direct
and shifted read budgets follow from integrating
those representatives. The actual shifted \(H\)
input on the weighted donors is \(\phi p\) plus
its fixed trap term, and its helper input is
identically zero. This pays the second shifted
budget without a leftover helper term.

The genuine unshifted \(H\) requires an additional
degree-two numerator through all five proper
groups. Here the physical scalar representative is
not a scalar-clock polynomial chosen freely.
Let \(\Phi_4=(Y^2-1)(Y^2-1/4)\), \(S=5/4\),
\(\Phi_5=(Y-z)\Phi_4\) and \(F=Y\Phi_5\).
The scalar polynomial \(R\) representing
\(Y/(Y-w)\) at all the actual weighted numerical
donors satisfies
\[
            (Y-w)R=Y-wF/F(w).
\]
Its degree is at most five. Thus the actual
\(h\) input is represented by
\(\kappa(\phi_1Y+\phi(w)R)\), with the separate
trap \(G\) correction. The first term is already
within the direct grade. For \(R\), the two
remaining leading-degree coefficients of the
true direct numerator on the five proper groups,
after removing the common nonzero amplitude,
are
\[
 -\frac{5S-3w^2+wz+2z^2}{60(z-w)\Phi_4(w)},
            \qquad
 \frac{8S-5w^2}{60\Phi_4(w)} .
\]
These include the *actual* scalar third coefficient
of \(\mathcal T(R)\) from the \(M_5\) comparison.
Both vanish at \(w^2=2,\ z=-w/4\), with live
denominators. The replay checks the full actual
quadratic, not just these closed-form factors.
The helper's true self then pays its original
unshifted \(H\) output without altering either
helper-zero shifted input.

The stdlib replay is exact in \(\mathbb Q(\sqrt2)\),
using guarded rational pairs, and uses sample signed
weights \(1,-2,3,-4,-2,5,-6,0\).
It verifies the genuine lower triangle, both
live signed trap weights, raw \(G\)-to-\(H\)
binding and adjusted \(D_3\), all **48** original
scalar and **32** direct/shifted marked outputs.
This is not a scalar quadrature or a complete
fold. No ninth, rooted order or upper improvement
is claimed.

Requires Python 3 only, with no source imports.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
