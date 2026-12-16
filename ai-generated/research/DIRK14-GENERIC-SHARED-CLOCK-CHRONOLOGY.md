# Generic shared-clock chronology from a terminal-family norm

This is a structural
extension of the pinned shared-label analysis, not an
exclusion of the remaining twelve-dead cases. It is
applicable to real ordinary width-20 DIRK14 with twelve
dead rows, including the unpinned terminal. No assertion
is made that its finite exceptional parameter set is empty.

In the [audited twelve-dead mask](DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md), \(F_6^+\) is entirely dead,
\(\dim(E_7^+\cap Z)=7\), and the eight live clock values
are distinct. For unpinned terminal \(\sigma=56b_{20}\ne1\)
the live \(F_7^+\) image is the shifted Legendre line:
the unique possible dead-supported nonpure model is
\(L_7\), and the pure image is read nonzero at the literal
terminal. With \(D=L_7'/56\) the actual terminal model is
\(\sigma xD(x)\), so the seven nonterminal live clocks
exhaust the roots of
\[
                  P_\sigma(x)=\sigma xD(x)+(1-\sigma)L_7(x).
\]
The same formula holds when pinned, by the audited
eight-node Lobatto inventory. In reflected variable
\(y=1-x\), let \(G_\sigma(y)=P_\sigma(1-y)\);
its roots are exactly the seven **nonzero live
reflected labels**. The literal reflected zero is
separate, since \(G_\sigma(0)=1\) for every \(\sigma\).

## 1. Generic nonvanishing of the ordered tuple integrals

For \(2\le k\le6\), consider
\[
 {\cal J}_k(u_1,\ldots,u_k)=
           \int_0^{u_k} y\prod_{h=1}^k(y-u_h)\,dy
\]
on ordered distinct roots of \(G_\sigma\).
There is a **finite algebraic exceptional subset** of the
terminal parameter line outside which every such integral
is nonzero. This is not a statement that all bad algebraic
values can occur in an actual tableau.

The leading coefficient of \(G_\sigma\) is
\(\gamma(\sigma)=429(7\sigma-8)\). In an actual tableau it
is nonzero (a polynomial with \(G_\sigma(0)=1\) and
seven distinct roots cannot drop below degree seven).
Put \(g_\sigma=G_\sigma/\gamma(\sigma)\), monic, and
\(\Delta(\sigma)=\operatorname{Res}_y(g_\sigma,g_\sigma')\).
The latter is nonzero whenever the seven labels are
distinct. Work over
\[
        A=\mathbb Z_{(1237)}
               [\sigma,\gamma(\sigma)^{-1},\Delta(\sigma)^{-1}].
\]
The coefficients of \(D,L_7\) in this normalization
are integers, and all integration denominators through
eight are units. At \(\sigma=1\) this ring admits the
specialization to \(\mathbb F_{1237}\): the leading
coefficient \(-429\) is a unit, and the seven roots
are \(1\) and the six distinct split Jacobi roots
\(184,435,507,731,803,1054\). They are all distinct,
so the discriminant is a unit too. The root \(y=1\)
in this **pinned** specialization is precisely the
live numerical origin in the original variable. It
must not be omitted. For generic unpinned \(\sigma\ne1\)
it is not a root, since \(G_\sigma(1)=\sigma-1\);
there is no artificial endpoint removal in the family.

Form the finite free ordered-root algebra by adjoining
\(u_1\) with \(g_\sigma(u_1)=0\), then dividing the
monic polynomial by \(y-u_1\) exactly (zero remainder);
adjoin \(u_2\) as a root of the remaining monic
polynomial, and so on through \(u_k\).
The rank is \(7\cdot6\cdots(8-k)\) over \(A\).
The inverted discriminant guarantees that after any
of the relevant field specializations the roots are
distinct and the ordered-root algebra parametrizes
precisely distinct tuples. In particular the pinned
split specialization is a product of fields indexed
by those tuples; there are no same-root or leading
degree-drop factors in this algebra.

Take the determinant of multiplication by
\({\cal J}_k\) on this finite free algebra. Its pinned
split reduction is the product of the nonzero tuple
integrals evaluated modulo 1237 by the finite calculation below (products over unordered
preceding roots at sizes 2–6 are
1192, 787, 994, 395, 636; the ordered product
raises each by the positive exponent \((k-1)!\)).
In particular the determinant is not zero as a
rational function of \(\sigma\). Its nonzero
polynomial numerator after clearing the already
guarded denominators has only finitely many
algebraic roots. Outside their union, multiplication
is invertible after specialization. An ordered root
tuple gives an evaluation homomorphism from that
specialized algebra to the coefficient field (or
its algebraic closure), so it cannot send this unit
to zero. This proves generic nonvanishing without
a search over parameter values. For \(k=1\) the
integral is \(-u_1^3/6\ne0\) directly.

## 2. Chronology forced by shared labels

Let \(Z\) be the twelve dead positions, \(\Lambda\)
their \(m\) reflected numerical labels, and \(e\)
the number of **nonzero live reflected labels**
also lying in \(\Lambda\). Count reflected zero
only as the literal terminal origin, never among
these seven or among the \(e\) shared nonunit labels.
In particular original unit can be a dead label
but it does not increment \(e\) merely because
literal stage 20 is live.

If \(u\in F_d^-\), multiplication by the dead hull
\(Q_\Lambda(Y)\) gives a pure of grade \(d+m\),
with possible nonzero reads only on the \(7-e\)
nonzero live labels outside \(\Lambda\). The literal
reflected origin has zero read on every reflected
pure. The sites counted here are distinct. Whenever
\[
                       d\le 7+e-m ,
\]
the \(14-d-m\) paid scalar powers suffice by
Vandermonde to kill this pure; in the empty-support
endpoint case no scalar test is needed. Thus \(F_d^-\)
is supported entirely on \(\Lambda\) for those degrees.
This is dual detection and not higher-grade mask
injectivity.

For \(m\ge5\), outside the finite exceptional
parameter set above, the first
\(\max(0,e+5-m)\) nonzero live labels in **physical
reflected chronology** must be shared. If the
\(k\)-th such label were outside, its first \(k+2\)
primitive defects vanish by the preceding paragraph.
The polynomial
\(y\prod_{h=1}^k(y-u_h)\) has degree \(k+1\) and
has zero actual seed-marked input through that row:
all older nonzero seed clocks are its roots, the
literal reflected origin is killed by \(y\), and
every seed-dead physical stage has \(g_s=b_s=0\).
Thus \({\cal J}_k g_k=0\) at the live row, impossible.
The bound on \(k\) is at most five because \(e\le m\)
and \(e\le7\), so all used tests are in the verified
range. This does not sort stages by numerical value.

In particular at \(m=5\), the shared nonzero live
labels are **exactly the initial block of length \(e\)**.
At the next outside live read, \(F_{e+3}^-\) must have
a nonzero entry: otherwise the same argument with
\(k=e+1\le6\) would pay its impossible tuple integral.
Its hull-multiplied restriction has \(6-e\) scalar
moments on the \(7-e\) outside live coordinates,
so is the exact one-dimensional nonzero cofactor
line there, with a nonzero read at every one of
those sites. This leaves an escape, not an
exclusion. At \(\sigma=1\) the exact finite guard
guarantees these conclusions without exceptions.

## 3. Paired-model block averages on the generic dead mask

For the unpinned twelve-dead case, the actual column
\(\zeta=P_\sigma(c)-e_{20}\in E_7^+\) is supported on
dead positions: \(P_\sigma\) is zero at the nonterminal
live roots and equals one at the literal terminal.
Its model is \((1-\sigma)L_7\), so this is precisely
a nonpure Legendre-supported direction with nonzero
literal origin read. On any dead block labelled
\(\lambda\) in reflected coordinates, its read is
the constant \(G_\sigma(\lambda)\). This factor
vanishes exactly at the \(e\) shared nonzero live
labels, not at literal reflected zero. For actual
\(u\in F_d^-\) with \(d\le6\), pair \(\zeta\) with
\(Y^ju\), grades paid \(7+d+j\le13\). Writing
\(M_\lambda(u)=\sum_{s\in Z,y_s=\lambda}u_s\), this yields
\[
         \sum_{\lambda\in\Lambda}
                     G_\sigma(\lambda)\lambda^j M_\lambda(u)=0,
                        \qquad 0\le j\le6-d .
\]
Thus the unshared weighted block-average image has rank
at most \(\max(0,m-e-(7-d))\), by the Vandermonde rank
on the unshared numerical labels. In particular at
five dead labels with at least one shared nonunit
label, the reflected cubic has zero block pool at
every unshared label. Indeed its total clock pools
then all vanish, since \(F_3^-\) is supported on the
five dead numerical labels and its scalar pairings
supply eleven moments. A nonzero cubic read at the
first reflected nonunit live label must be balanced
by genuine dead-coordinate reads at that same clock;
it cannot be balanced by a second live row (live
clocks are distinct). This block-average result is
exact also at exceptional terminal parameters. It
is not a claim that every individual unshared cubic
entry vanishes, or that the exceptional parameters
have been eliminated.

### Exact specialization check

```python
from itertools import combinations
from math import prod
p = 1237
roots = [1, 184, 435, 507, 731, 803, 1054]
def integral(a, earlier):
    c = [0, 1]
    for r in (*earlier, a):
        c = [(-r * (c[j] if j < len(c) else 0) + (c[j-1] if j else 0)) % p
             for j in range(len(c) + 1)]
    return sum(z * pow(j+1, -1, p) * pow(a, j+1, p) for j, z in enumerate(c)) % p
for k, expected in enumerate([1192, 787, 994, 395, 636], 2):
    values = [integral(a, A) for a in roots
              for A in combinations([b for b in roots if b != a], k-1)]
    assert all(values) and prod(values) % p == expected
```

## A genuine scalar exception to the shared-clock tuple guard

This is an exact scalar quadrature example, **not an RK
tableau or a new stage-width result**. It shows why the
finite exceptional parameters in the preceding argument cannot simply be
discarded by interpolation or sign of the live weights.

Let \(L=L_7\) be shifted Legendre normalized at one,
\(D=L'/56\), and \(A(y)=(1-y)D(y)+L(y)\).
In reflected variable the live nonunit hull is
\(G_\sigma(y)=\sigma A(y)-L(y)\).
The polynomial
\[
             C(u)=L(u)A(2u)-L(2u)A(u)
\]
has opposite signs at the rational endpoints
\(1671996/10^7,\ 1671997/10^7\). The [exact replay](dirk14-z12-scalar-shared-exception-replay.py)
checks these signs and also
\(A(u)<L(u)<0<A(2u)\) throughout the interval
by rational interval Horner. Thus some real root
\(u\) there has \(0<\sigma=L(u)/A(u)<1\) (this
one exceptional parameter is near \(0.787329\)), and
\(u,2u\) are both distinct nonzero roots of \(G_\sigma\).
The two-site tuple test vanishes:
\[
    \int_0^{2u} y(y-u)(y-2u)\,dy=0.
\]

This parameter gives a genuine admissible scalar live
rule, rather than an algebraic hull with missing real
roots. For \(0<\sigma<1\), at the seven distinct interior
zeros of \(L\), the signs of \(G_\sigma\) are those of
\(L'\), since \(\sigma(1-y)/56>0\). They alternate, so
there are six roots in the six interior gaps. At the
last zero of \(L\) its derivative is positive, whereas
\(G_\sigma(1)=\sigma-1<0\), so the seventh root lies
between that last zero and 1. This exhausts the degree;
all seven roots are simple and interior. Add literal
reflected zero. The unique cardinal weights are exact
through degree thirteen: in the original variable the
degree-eight live hull \((x-1)P_\sigma(x)\) is orthogonal
to degrees through five by the defining Jacobi and
Legendre orthogonalities, so polynomial division
gives exact quadrature. Interior weights are positive
by the squared-complement test with factor \(1-x\),
and the literal terminal weight is \(\sigma/56>0\)
by integrating \(P_\sigma\): its terminal read is one,
all other reads are zero, and \(\int_0^1xD=(1/56)\int_0^1xL'=1/56\)
by integration by parts and \(\int L=0\). Independently,
if any nonterminal weight vanished, multiply \(1-x\) by
the square of the hull of the at most six remaining
nonterminal labels. This degree-at-most-thirteen test
would have zero quadrature and strictly positive integral.
Thus even positive
and entirely interior nonendpoint live clocks do not
remove the tuple exception. The additional DIRK
rooted/chronological identities may of course still
exclude such a parameter in a tableau.
