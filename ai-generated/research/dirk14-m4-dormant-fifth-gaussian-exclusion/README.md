# DIRK14 width-19 M₄ invariant F₄: no dormant proper fifth after active origin

Use the real width-19 order-14 ordinary DIRK C(2), terminal-one,
full-E₁₁ M₄ chart with f₄=2, f₅=4. The
[invariant-mask five-head bank](../dirk14-m4-invariant-fourth-five-head/README.md)
allows a possible first active origin (clock zero, nonzero w)
at the fourth retained head row, followed by a fresh dormant
proper fifth (w=0). This packet excludes that type, for **all
reverse-core dimensions k≤2**. It does not exclude a fifth
active proper value or the separate repeated fifth type.

## 1. A forced three-node Gaussian contact

The compressed bank is just the exact anchored linear reads
on the two mask-complement rows, not a compressed RK method.
In the stated type its first five retained rows are
a,b,c,0,t, where a,b,c,t are distinct proper nonzero clocks,
the fourth w is nonzero, the fifth w is zero. The terminal
identity e_s=G(c)+u_s+wS(c), G=xD, deg S≤3, implies
S(0)=0 because of the active origin, and t is an
interior root of D because the proper fifth is dormant.
It cannot be the actual terminal: at least seven distinct w
labels are needed by the numerical strip and only four have
appeared. The genuine degree-five commutator refunds the
fifth diagonal using the four earlier distinct active labels;
its exact head moments give the paid four-site contact
with x dx through degree five, as in Section 2 of the
[earlier core-free supplement](../dirk14-m4-invariant-fourth-corefree-active-zero/README.md).
This last contact uses only the original five linear reads
and does not use k=0 (the fixed-divisor use there is separate).

Normalize clocks and matrix by t, so the dormant label is 1.
The four-contact scalar ratio at the active zero is zero,
and its other three ratios are nonzero. Thus the paid
quadrature is really on the three proper roots of V, and
is exact through degree five for x dx on [0,1]. It forces
V to be the monic degree-three Gaussian polynomial for
that measure (test V times each polynomial through degree
two in the positive fixed Gram):

    V=x³−12x²/7+6x/7−4/35.

Write I(x)=(42x²−44x+9)/84. At a root y of V,
I(y)=∫₀¹ x V(x)/(x−y) dx, by direct division.
The four-site divided difference has denominator
y V'(y) at the proper y, while the exact three-node
Gaussian weight is I(y)/V'(y). Therefore, after a
common nonzero rescaling of w, the true head at
each of these three proper states is 1/I(y).
The fourth active-zero amplitude is not prescribed.

## 2. The actual sixth proper state

The next retained state exists and is proper: inactive
zeros have been omitted, all active zeros have already
been merged for the exact linear bank, and additional
head-active clock labels still occur. It can be a
new proper label, or an unequal repeat of one of the
four existing proper labels. The original masks and
state compression have the same grade guards as in
the earlier bank.

Let W=(x−1)V and U₁=J[xW], U₂=J[x²W]. These two
anchored inputs vanish through the actual first five
retained rows. If the sixth label is new, the
degree-five commutator cap wP₃ and its initial
zeros at a,b,c,0 make it identically zero. Its
first nonzero input at the sixth then makes that
reduced diagonal zero. If the sixth repeats, both
inputs are zero there already. Thus both numerical
advances vanish through the sixth in either case.

The primitive head errors for those two inputs have
degrees at most two and three. Their values vanish
at the active zero, so they factor x. At the three
proper active Gaussian sites, the remaining affine
and quadratic multipliers are uniquely prescribed
by the remainders of I U₁/x and I U₂/x modulo V.
Set

    A=−(15x−14)/220500,
    B=−(180x²−195x+26)/1543500.

Then the next read obeys U₁=x w A and U₂=x w B.
In particular a repeat with differing head at a,b,c
would imply U₁=U₂=0 there. Directly

    U₁=x²(x−1)²(5x−2)(7x−6)/210,
    U₂=x³(x−1)²(30x²−35x+8)/210,

whose only common roots are 0 and 1. A repeat of 1
with nonzero w is impossible because A(1)≠0.
A fresh dormant read is also impossible by the
same common-root computation.

For a fresh active proper label, eliminate xw.
The exact identity

    B U₁−A U₂ = −x²(x−1)²(15x−13)V/1543500

forces the sixth to be X=13/15. Here A(X)≠0
and w_X=U₁(X)/(X A(X))=5096/2025.

## 3. Its genuine terminal fit has a nonzero exact residue

Write the degree-at-most-two polynomial Σ(x) for
−S(t x)/(t x) in the head normalization. At a proper
unmasked nonterminal state the true terminal equation
gives D(t x)=Σ(x)w. At the first three proper states,
w=1/I, so Σ is exactly the remainder of D(t x)I
modulo the monic V. No independent choice of its
three coefficients remains.

At X=13/15 the actual proper sixth is still nonterminal
(the established w-label bound guarantees more stages).
Its genuine terminal condition therefore requires

    X A(X) D(t X) − U₁(X) [D(t x)I mod V]_(x=X) = 0.

Over the rationals this expression is the following
polynomial multiplied by the nonzero 2483/37674492187500:

    9519939 t⁶ − 33211035 t⁵ + 44562375 t⁴
      − 28796625 t³ + 9140625 t² − 1278225 t + 55325.

Its gcd with D is 1 by the independent exact Euclidean
replay. As an extra check, the product of the expanded numerator (including 2483) on
the six split D roots is 974 modulo 1237, and 782
modulo 1361. Thus no real choice of the dormant fifth
t can pay its forced active sixth. This proves the
scoped exclusion.

    python3 -B replay.py
    lean -j1 GaussianSixthScalar.lean
    sha256sum -c SHA256SUMS

The rooted-grade transfer is mathematical. The Python
checks all rational polynomials and gcds; stock Lean
checks the cleared cross and terminal factor algebra.
