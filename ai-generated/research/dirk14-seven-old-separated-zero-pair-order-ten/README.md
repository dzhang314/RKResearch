# Separated live zero pool gives a literal real 20-stage DIRK of exact order ten

This verifies a **real 20-stage ordinary DIRK, exact order ten**
in a genuinely different topology from the earlier
[order-eleven double-center tableau](../dirk14-seven-old-late-origin-order-eleven/README.md).
It does not improve the real order-fourteen width bound.

Keep the seven old rows and their degree-four decoder, plus the
two first-forward raw zero helpers with output mass zero.
The first **active** forward row and the very last row are
two distinct physical rows at the same strict proper clock.
Their original output weights are \(+1,-1\), respectively.
Nine ordinary live proper rows sit between them. There is no
late origin or additional active copy at an endpoint. Unlike
the [adjacent terminal pair](../dirk14-seven-old-terminal-zero-pair-order11-cap/README.md),
the actual next adjoint \(h=N^\top D_1\) has **nonzero pooled
value at the shared label**.

## Exact scalar/causal ingress

In centered reverse coordinate \(U=2(1-c)-1\), the first two
ordinary clocks (after the first active pair member) are
\(U=\pm5/9\), arranged by the checked literal order. Then come
the ordinary center and the six remaining arms, from radii
\(3/11,\ 1/3,\ \sqrt{965/1287}\).
The endpoint and ordinary cardinal weights integrate degree
thirteen exactly. Both physical copies share
\[
                     U_{\rm pair}=5902/70455 .
\]
Their weights cancel on scalar moments without pooling their
matrix rows. Scalar and restore guards, including the live
first three late evaluations, are checked.

For clarity, the last squared radius is obtained from the
ordinary hull moment
\[
 D=I(Y(Y-1)P_0(Y)),\quad
 \delta=I(Y^2(Y-1)P_0(Y))/D,\quad
 P_0(Y)=(Y-(5/9)^2)(Y-(3/11)^2)(Y-(1/3)^2),
\]
where \(I(Y^j)=1/(2j+1)\). All scalar weights are live.
The new shared label pays the true first forced support moment,
not a fitted clock. Take \(a=(5/9)^2\), and \(p(U)\) the
degree-six hull of the ordinary arms after the first three
ordinary rows. The actual \(Z_7\) input
\((1-U^2)U(U^2-a)(U-U_{\rm pair})\), with zero helper entries,
vanishes at the first pair member and first three ordinary
rows. For localized \(D_1=d\) and \(h\perp Z_7\), the other
pair output also vanishes there, so \(\int (Jp)z=0\) is
chronology-forced by the seven true retained adjoint moments.
It is affine in \(U_{\rm pair}\); the scalar code solves this
identity with nonzero coefficient and verifies it exactly.

## Literal raw solve and original replay

Use the same three primitive restores and causal \(\mu\) chart
as in the prior two-helper fold, with the two physical weights
of opposite sign, not an artificial pooled weight. Only live
active weights are used as divisors. The exact field ranks are:

- 24 for all retained \(D_1,\ldots,D_6\) on actual \(Z_7\);
- 29 after imposing literal \(D_1=d=\xi^2 w_{\rm pair}/2\)
  supported on the two copies, \(\xi=(U_{\rm pair}+1)/2\);
- 32 after imposing the genuine \(h=N^\top d\) on \(Z_7\).

Each coefficient and augmented rank is the same. No tie on
\(D_2\) is used. The exhibited physical tableau is the
canonical exact solution at rank 32. Independently, \(h\) on
shallow \(Z_8\) and untied \(D_2\) on shallow \(Z_8\) are
consistent at ranks 33 and 34, respectively, with a
three-dimensional true \(h\) image. Those extra shallow
positions do not assert the additional unary order-eleven
conditions and are not used to change this certificate.

The original twenty-entry matrix is rebuilt with literal
old-donor coefficients. The replay checks lower
triangularity, physical row sums, the two zero helper weights,
the separated opposite live pair, the nonzero actual \(h\)
pool, and the lifted adjoints on every original column.
It verifies all **1,205** original rooted conditions through
ten and computes all 1,842 size-eleven conditions; exactly
575 of the latter fail. The first failed canonical shape
has two leaves and an eight-node bush as root children,
and direct evaluation proves
\[
                     88 b^\top[c^2\odot A(c^7)]\ne1 .
\]

All 336 original mixed reads with a size-seven child and
the seven admissible clock paddings hold. All lower children
have pure weighted primitives by the true restores, and
there cannot be two size-seven children at total size at
most fourteen. Thus the original max-child-seven family
through fourteen is retained, as well as scalar precision
thirteen. None of these statements is full order fourteen.

The executable predecessor is the linked order-eleven
packet's geometry, which in turn loads the literal old bank.

    python3 -B replay.py | diff -u expected.txt -
    sha256sum -c SHA256SUMS
