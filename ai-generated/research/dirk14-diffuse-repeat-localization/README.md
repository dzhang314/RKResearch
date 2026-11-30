# Causal localization of a genuinely nonflat diffuse repeat

This is a scope-specific necessary condition for a normalized reverse
four-mark flag, not a DIRK stage bound. One earlier proper clock is
reused, with the actual two values of the diffuse height at that clock
different. A repeat of the zero clock is not covered by the proper
repeat localization. The proof does not assume positive quadrature
weights or a prior numerical prefix.

Use real chronological clocks X, with the first zero origin. Let Jp
be the primitive vanishing at zero, h the actual diffuse height, and
Ahat a causal action. The true low equations under consideration are

    Ahat p = Jp + h T(p)       (p of degree at most five)
    Ahat(h X^j) = h Rj         (j=0,1,2),

where T is linear, T(1)=T(X)=0 and T(X^2)=1. The Rj are actual
polynomial ratios, not parameters fitted independently at the repeat.
In the four-mark order budget T(X^i) has degree at most i-2 for
2<=i<=5 and Rj has degree at most j+1. In particular, the first
proper height at x!=0 is x^3/6 by the scalar and linear equations.

## Remove a true repeated row by a signed comparison

Suppose a proper clock z!=0 has occurred, and call its first and
repeated heights h0 and h1, with delta=h1-h0!=0. Write w0,w1 for
the two actual rows on all scalar donor sites visible at the repeat,
where the two taps at z are summed in w1, and w0 is padded by zeros.
Put Q=w0-h0(w1-w0)/delta. Comparing the true scalar reads gives

    Q(p)=Jp(z)                  (degree p <= 5).

For the marked tests, use the first-height clock profile H on these
distinct donor sites: H agrees with h at every donor except the
new repeat, where instead it is evaluated at the first occurrence.
The actual repeated row differs from w1 acting on H X^j by
d delta z^j, where d is its actual diagonal. Comparing the true
marked reads therefore gives

    Q(H X^j) = h0 d z^j         (j=0,1,2).

All hypotheses here concern the chronological action, not an
independent interpolation on weights at the repeat. The formula
also holds when h0=0.

Suppose the only distinct donor sites are 0,z and at most two
other proper sites. With zero or one other site, the polynomial
X(X-z) times the product of the squared other-site factors
has degree at most four, vanishes on every donor, and has a
nonzero integral from 0 to z; this contradicts scalar exactness.
With two other sites a,b, their weights in Q are nonzero: test
X(X-z)(X-b)^2 and X(X-z)(X-a)^2 separately, whose signed integrals
are each nonzero. In fact the exactness equations on the degree-four
donor hull and its X multiple force a/z,b/z to be the two roots of
t^2-t+1/5. This follows from the monic quadratic's orthogonality
to 1,t for the weight t(1-t) on [0,1] (the moment pair has
invertible Gram matrix). The contradiction does not need their
explicit values.

Subtract the z multiples of the j=0 and j=1 marked comparisons
from the j=1 and j=2 ones. The origin has height zero, the repeated
clock drops out, and the determinant on H(a),H(b) is
Q_a Q_b (a-z)(b-z)(b-a), nonzero. Both other heights must be zero.
But at least one of a,b is the first or second chronological proper
clock. The first proper height is live. The second cannot be zero:
then the true h read forces the tap of the first proper to vanish,
and the origin and self alone cannot integrate X and X^2 with zero
quadratic defect. Thus a nonflat proper repeat needs at least three
other chronological proper clocks already present.

A flat repeat (equal heights) does not change any of the normalized
low equations. Delete its row and aggregate all later taps at
its equal scalar/marked donor into the row of the first occurrence.
The same scalar and all three actual marked reads remain exact.

## The rigid nonflat repeat in the four-proper polynomial chart

Here is the further localizer, stated with every polynomial identity
it needs. Suppose exactly four distinct proper clocks have already
paid their true low reads, with v the fourth; their hull with the
origin is M. Assume the following normalized four-proper
polynomial data (these are preceding-row identities, not conditions
imposed at the proposed repeat):

* p of degree four interpolates their heights and h(0)=0;
  its leading coefficient is alpha!=0. An affine monic q gives
  F=q p-alpha M of degree at most three, and G=JF.
* C,U0 have degree at most two and B0,B1 have degree at most one.
  They obey G=p C+M B1 and Jp=p U0+M B0. The adjusted marked
  ratios for q h and h against the representatives F and p are
  respectively C and U0 (subtract T(F) and T(p) from their true
  ratios).
* omega=alpha C+q B1 is a nonzero constant. For some constant
  Delta, the mark (Delta X q-omega)h has the scalar representative
  Delta X F-omega p of degree at most four, primitive
  (Delta X-B1)G, and adjusted ratio (Delta X-B1)C.
* K=B1 U0-C B0 is a nonzero polynomial of degree at most two
  and vanishes at 0 and v.

All three marked tests here are linear combinations of the true
h,hX,hX^2 reads. In particular the third bullet is not an additional
test family or a candidate residual at the new row.

This part covers any newly proposed row z at a previously used
proper site, with a genuinely different height h1. All donor
surpluses after substituting a representative are confined to the
new self tap d. Set E_q=h1 q-F, E_0=h1-p, V=h1 C-G, taking
these at z. The two indicated marked comparisons give

    V = d E_q
    (Delta z-B1)V = d(Delta z E_q-omega E_0).

Hence d(B1 E_q-omega E_0)=0. The polynomial identities give
B1 E_q-omega E_0=-alpha V, so d V=0 and V^2=0, therefore V=0
over the reals. Because M(z)=0, V=(h1-h0)C(z); the height
difference forces C(z)=0. Nonzero omega implies q(z)!=0,
so E_q=(h1-h0)q(z) is nonzero and d=0. The actual unpadded h
comparison then gives

    (h1-h0) U0(z)= d(h1-h0)=0.

Therefore C(z)=U0(z)=0 and K(z)=0. As z is proper and the only
roots of K are 0 and v, the nonflat repeat must be an immediate
repeat of the fourth proper clock. Its diagonal vanishes. The
same reasoning at origin would not localize it further.

In that remaining proper case the signed comparison quadrature
above additionally gives

    J M(v) = J p(v) = J(X p)(v) = 0
    J(X^2 p-alpha X M)(v) = 0.

The last polynomial has degree at most five, and equals X^2 h
on the pooled donor labels. These equalities are necessary,
not a new existence or impossibility result for the case.

When the companion four-proper chart also excludes any fifth
distinct proper clock before a repeat, the two reductions leave
only physical row six for a nonflat proper repeat (origin, four
proper, repeat of the fourth). This conclusion is conditional
on the stated four-proper polynomial identities and that
fifth-distinct exclusion. Neither a nonflat origin repeat nor a
different low flag is asserted to be impossible.
