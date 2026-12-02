# Real DIRK14 M6 (1,2): exact two-receiver ghost opening and no fixed-grid zero diagonal

**Exact scope.** Use the original real width-19 order-14 DIRK
tail and actual zero-weight extra raw of the
[ghost column proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-ghost-taps/README.md).
Assume it is the two-receiver case: the extra physical raw
\(j=16\) has \(b_j=0\), \(d^\sharp_j\ne0\), with exactly two
later proper ordinary raw receivers and the literal terminal.
Let \(a,b\) be the reflected clocks \(1-c\) of those two
proper receivers, in **reverse physical order** (the
literal last proper one is \(a\)). Let \(z=1-c_j=1-\theta\).
Both \(a,b\) are distinct proper fixed Lobatto values.
Then \(z\) equals neither \(a\) nor \(b\); the actual
normalization of the second proper cubic and actual
ghost diagonal are the rational formulas below.
For any fixed-grid \(z\) (including numeric zero or one)
the ghost diagonal is nonzero. No chronological relation
between numerical \(a,b,z\) is assumed and no full raw-16
or stage-bound claim is made.

## 1. The first two true reflected proper rows

Use \(N=A^{\mathsf T}\) in the original forward indices
and \(y=1-c\). For the signed real normalizations, write
\(D_a=d^\sharp_{i_a}/b_{i_a}\) and
\(D_b=d^\sharp_{i_b}/b_{i_b}\), where \(i_a,i_b\) are the
two true later proper raws. Let
\(\delta_a=A_{i_ai_a},\delta_b=A_{i_bi_b}\)
and \(B_{ba}=N_{i_b,i_a}b_{i_a}/b_{i_b}\).
Both actual raw ordinary weights in these quotients are
nonzero. Later than the ghost are only those two proper
weights and the literal terminal, with no hidden later
ghost input. The terminal reflected clock and \(d^\sharp\)
entry are zero.

The true \(N(by)=by^2/2\) on the first of these rows gives
\(\delta_a=a/2\). The literal cubic at that row gives
\(D_a=a^3/6\). Its genuine quartic divided by cubic gives
\(L_4(a)=3a/2\), where
\(N(by^3)-by^4/4=d^\sharp L_4(y)\) with \(L_4\) affine.
At the second row actual moments of degree one and two
give
\[
 B_{ba}a+\delta_b b=b^2/2,\qquad
 B_{ba}a^2+\delta_b b^2=D_b+b^3/3 .
\]
On clock set \(\{0,a,b\}\) the exact relation
\(y^3=(a+b)y^2-ab\,y\) holds. Thus the true quartic at
the second row, ordinate divided by its own \(b_{i_b}\)
but not yet by \(D_b\), is
\[
              D_b L_4(b)=(a+b)D_b+\frac{b^3(b-2a)}{12}.        \tag{1}
\]
This identity includes a potentially zero \(D_b\).

At the actual zero-weight ghost the paid two-receiver
column formula gives \(L_4(z)=a+b\).
If \(z=a\), the first proper read forces \(b=a/2\);
if \(z=b\), (1) forces \(b=2a\).
The exact fixed-pair check below excludes both relations
at all proper Lobatto roots. In particular (1) also
precludes \(D_b=0\), since \(b,b-2a\ne0\).
For \(z\ne a,b\) affine interpolation of \(L_4\) at
\(a,z\) and (1) therefore give
\[
 D_b=\frac{b^3(b-2a)(z-a)}{12(b-z)(b-a/2)},\qquad
 B_{ba}=\frac{b^3/6-D_b}{a(b-a)},\qquad
 \delta_b=b/2-(a/b)B_{ba}.
\]
All actual denominators have been checked nonzero.

## 2. The true cubic advance fixes the ghost diagonal

The genuine \(N d^\sharp=d^\sharp H(y)\) has affine \(H\)
since it belongs to \(M_4=dP_1\). On the same two actual
proper rows,
\[
 H(a)=a/2,\qquad H(b)=\delta_b+B_{ba}D_a/D_b .
\]
At the ghost, dividing the original advance by its actual
nonzero \(d^\sharp_j\), its two literal proper taps from
the parent give
\[
 \delta_j=H(z)-\frac{D_a}{a(a-b)}-\frac{D_b}{b(b-a)} .
\]
There is no contribution from the literal terminal
\(d^\sharp_s=0\), and no contribution from earlier
forward rows by the transpose triangle. Substituting
the displayed proper-row formulas and clearing their
nonzero factors gives the same exact rational expression
\[
             \delta_j=
 \frac{ab(a+b)+(a^2-4ab+b^2)z}{2(a-2b)(2a-b)} .
\]
No choice of the sign or magnitude of the normalized
\(d^\sharp_j\) remains in this expression. It is the
actual internal diagonal, not the value inferred by
treating the raw as an ordinary weighted stage.

If \(z\) is a fixed-grid clock, it lies in
\(\{0,1\}\cup D^{-1}(0)\), because the proper fixed
root set is reflection-invariant. Its distinctness
from \(a,b\) has been proved. The fixed 180 ordered
cases (\(6\cdot5\) choices of \(a,b\), then six fixed
choices of \(z\)) have nonzero displayed numerator in
each complete split field below. Therefore the
characteristic-zero numerator is nonzero for every
fixed-grid placement. At a general nongrid \(z\) the
displayed possible zero numerator has not been excluded.

## 3. Two exact arithmetic modes and the fixed split lift

The code checks the exact symmetry of the fixed
integer hull and every half/double ordered pair.
For every fixed \(a,b,z\) in each of the four
complete split fields, standard mode evaluates the
closed rational expression after verifying all
denominators. Direct mode independently uses the
rational sequence of actual proper-row normalizations
and affine \(H\) above, before reducing.
Their identical denominator and numerator receipts are
in the replay. The fixed degree-six hull is monic
integral after dividing by leading \(429\), with
distinct complete roots at every prime used.
Consequently nonzero products certify characteristic-zero
nonvanishing over the fixed fields. No unknown
nongrid clock, original row, or signed amplitude is
reduced or discarded.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify the two pinned sources and replay
the input-paved ghost taps and all new fixed cases.
No compiler or numerical fit is used.
