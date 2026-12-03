# A last clock pad removes the cubic sixth print at seven or eight off labels

Use the real [degree-seven \(12+8\) fold](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md)
with five individually pure old measured evaluation labels,
their hull \(B\), all old output support there, and the
genuine \(BP_3\subset Z_9\) obtained from the actual old
\(d,cd,c^2d\) pads and corolla. Retain the actual
arbitrary-input old primitive and decoder hypotheses of
that fold. The true old sixth primitive discrepancy
\(\rho_6=A_oc^6-c^7/7\) is zero at a measured endpoint
\(X=1\), and nonzero at some measured label.
There is no assumption on rank or on another old print.

This proves an obstruction in either of these cases:
- Eight different numerical off labels, all new rows
  disjoint from the measured old labels, and \(D_1\ne0\).
  In particular it holds if there is no numerical new
  origin, as when both endpoints are measured old.
- Exactly seven off numerical labels and no numerical
  new origin. The extra physical row is either a shared
  singleton or a second copy of one off proper label.
  No assumption on individual or whole pool signs is
  needed.

Here "off" means not a root of \(B\).
The claim is about honest ordinary order fourteen
in the stated fold, not an unrestricted stage bound.

## Original grades and the actual cubic read

Write \(W_j=Z_j^\perp\), \(X=1-c\) and \(M\) for the
literal lower weighted transpose in physical reverse
chronology. The true grades give \(BP_j\subset Z_{j+6}\)
for \(j\ge3\), \(XW_{j+1}, M W_{j+1}\subset W_j\)
for \(j\ge8\), and \(D_j=M(wX^j)-wX^{j+1}/(j+1)\)
in \(W_{13-j}\) for \(j\le5\). The original new
\(\rho_6\) residual \(\Gamma=Z(\rho_6)\) is in \(Z_8\).
All seven true full printed moments against \(P_6\)
are paid by rooted sizes \(8,\dots,14\).

For eight distinct off labels \(BP_7\) gives \(D_0=0\).
If there is no new origin, \(D_1\ne0\) at the first live
proper row by the incompatible \(D_0,D_1\) self tests.
Some new weight is live by
\(\sum_{\rm new}w B(X)^2=\int_0^1B(X)^2\,dX>0\),
of scalar degree ten. If \(D_1\ne0\), the \(BP_6\) tests
make its weights times \(B\) the nonzero highest
cofactor \(\nu/Q_8'(X)\) of the eight new labels.
The four vectors \(D_1,XD_1,X^2D_1,X^3D_1\) lie
in \(W_9\) and are independent. Hence \(Z_9=BP_3\)
on these rows, and \(\Gamma=B R_3(X)\).
But the **fourth** genuine clock pad \(X^4D_1\)
lies in \(W_8\) and must still annihilate \(\Gamma\).
Its pairing equals \(\nu\) times the cubic coefficient
of \(R_3\): the numerator in the eight-point highest
cofactor is \(X^4 R_3\), of degree at most seven.
Thus \(R_3\in P_2\), a stronger conclusion than mere
saturation at \(Z_9\).

## Seven off labels with no new origin

Let \(K\) be the space of raw vectors with all seven
off coordinate sums zero. It is one-dimensional,
an actual shared unit axis or an actual opposite
pair line, and \(X\)-invariant. The \(BP_6\) tests
give \(W_{12}\subset K\), with \(D_0,D_1\in K\).
At least one is nonzero by the first live proper self
test. Hence \(K=W_{12}\).

If \(MK\subset K\), use the
[earliest-pivot causal quotient](../dirk14-causal-clock-quotient-strict-flag/README.md)
by \(K\), which preserves the clock diagonal and
the two scalar vector identities. The projected \(w\)
is nonzero: otherwise \(w\in K\) would give all off
pools zero, contradicted by the original \(B^2\) test.
At the earliest live quotient coordinate the two
identities require diagonal \(X_i\) and \(X_i/2\).
All retained clocks are proper, including if one
member of a real equal-clock pair was pivoted. This
contradiction uses only linear projection of scalar
equations, not rooted or coordinatewise product
transport.

Therefore for a generator \(u\) of \(K\), the true
\(G=Mu\in W_{11}\) has nonzero off pooled projection.
By \(BP_5\), its seven off pools times \(B\) give a
nonzero highest cofactor \(\nu/Q_7'(X)\).
Consequently \(K,G,XG,X^2G\) are four independent
directions in \(W_9\), and again \(Z_9=BP_3\).
For the actual \(\Gamma=B R_3(X)\), use now the
genuine \(X^3G\in W_8\). Its pairing equals the
same \(\nu\) times the cubic coefficient, by degree
six on the seven off labels. This forces \(R_3\in P_2\)
even when the physical pair heights differ or one
individual weight is zero.

## True printed moments finish

In either case the original full print agrees on
every weighted coordinate with the single polynomial
\(S=D(\rho_6)+B R_3\) of degree at most seven.
The old copies satisfy the equality by their
literal values; the new ones satisfy it by the
actual residual. The seven true printed moments
are therefore exact integrals \(\int S P_6=0\),
by scalar degree thirteen. Since \(S(1)=0\),
test against \(S/(X-1)\). The strict negative
integral of \((X-1)(S/(X-1))^2\) forces \(S=0\),
contradicting the nonzero actual old print.
No Gaussian model, selected Jacobi ratios, or
nonzero individual new weight was required.

The replay illustrates both exact highest-cofactor
degree computations; the proof supplies the causal and
rooted transfers above.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
