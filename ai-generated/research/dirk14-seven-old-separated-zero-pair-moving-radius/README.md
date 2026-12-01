# Genuine scalar motion preserves two literal width-20 ordinary order-eleven witnesses

This moves the first reflected ordinary radius in the
[separated-pair chart](../dirk14-seven-old-separated-zero-pair-order-eleven/README.md).
The two resulting literal matrices at radii \(111/200\) and
\(9/16\) are real twenty-stage ordinary DIRKs of **exact order
eleven**, distinct from one another and from the frozen
\(5/9\) witness. It does not assert full order twelve or
improve the order-fourteen width bound.

## Guarded real scalar motion

Use centered reverse clock \(U=1-2c\), and parameter \(a\)
for the square of the first reflected ordinary radius.
The other squared scalar sites are \(0,1,b,c_0,\delta\),
where \(b=9/121,\ c_0=1/9\) and
\[
  \delta(a)=\frac{45331a-32195}{143(477a-317)}.
\]
The old weighted endpoints \(U=\pm1\) and the new
ordinary center and reflected pairs are unchanged in role.
Let \(\mathcal I(P)=\int_0^1 P(u^2)\,du\) and
\(F_0(Y)=Y(Y-1)(Y-a)(Y-b)(Y-c_0)\).
Then \(\delta=\mathcal I(YF_0)/\mathcal I(F_0)\) makes the
degree-six hull orthogonal to 1. Its cardinal rule is
exact to degree six in \(Y\), hence degree thirteen in
\(U\), and the two physical opposite weights still cancel
only on scalar polynomials. The new co-site proper label is
\[
 U_*=-\frac{39(7a-3)(419903a-112471)}
 {1190(47619a^2-62446a+20363)} .
\]
It solves the same exact first chronology moment as
in the baseline, using the two first ordinary reflected
arms and the ordinary center.

On the closed rational interval \(a\in[23/75,8/25]\)
Bernstein signs certify \(\delta\in(7/10,4/5)\),
\(U_*\in(1/20,1/8)\), every old/helper/weighted
separation guard, the live original cardinal sign pattern
\((+,+,+,+,-,+)\) by squared site, and the strict
three-restore determinant. The two chosen rational
radii have genuinely different \(a\) in this interval.
The actual degree-fourteen scalar defect is strictly
varying: up to the positive scale \(2^{-14}\), it is
\(\mathcal I(Y F_0(Y)(Y-\delta))\), whose derivative has
one strict sign on the interval. This is not a reweighting
gauge of the same scalar rule.

## Literal rooted checks at two moved radii

At each rational radius the actual rank-34 affine chart,
optional \(D_2=\lambda h+\eta d\) construction, and
true \(N^\top h,N^\top D_2\) actions are rebuilt.
The original undivided rank is 41. The same-rank 42
shallow \(D_3\) repair changes the literal matrix but
retains both actions. Each final candidate has row sums
\(c\), 20 physical lower triangular rows, both zero
helper weights, exact \(+1,-1\) original weights at
a shared strict proper clock, and a nonzero pooled
actual \(h\). All original weighted adjoint lifts are
checked in their real number fields.

Every one of the 3,047 conditions through order eleven
passes for each candidate. The size-twelve census has
1,814 failures of 4,766 in each, with first strict
\(672 b^\top[c^3\odot A^2(c^6)]\ne1\).
All 67 shallow cubic-padded size-eight children pass;
the 48 unary members do not at these points. All 336
size-seven mixed conditions, and hence the full
max-child-seven family through fourteen, still pass.
At each selected point the exact fixed-\((h,D_2)\)
\(D_3\) pencil has the same genuine incompatible unary
action pattern as the earlier baseline. None of
these finite positive or negative high replays is
extrapolated to every radius in the interval.

## Two genuine untied size-twelve gates

Let \(F=c^8\), \(z_F=F_{\rm new}-E D(F_{\rm old})\),
and \(d=D_1\) on the literal opposite co-site pair.
Assume \(D_0=0\), scalar precision at least eleven,
and the ordinary order-ten value \(b^\top AF=1/90\).
Then the actual physical order-twelve reads satisfy
\[
 \begin{aligned}
 B_1 &= b^\top[c^2\odot AF]-1/108=D_2^\top z_F,\\
 B_2 &= b^\top[c\odot A^2F]-1/1080=-h^\top z_F-B_1/2 .
 \end{aligned}
\]
For the first, the reverse expansion of \(c^2\) and
the physical lift leave only \(D_2\), because the
entries of \(z_F\) coincide at the shared clock.
The integrated \(c^2\) term uses only the scalar
moment of \((1-c^3)c^8/3\). For the second, apply
the integrated \(c\) weight to \(AF\): its scalar
primitive term is \((b^\top AF-b^\top[c^2\odot AF])/2\).
The remaining \(D_1\) term is
\(d^\top z_{AF}=h^\top z_F\) by the unary formula,
since its old polynomial correction cancels on the pair.
These are two **untied** necessary conditions:
\(D_2^\top z_F=h^\top z_F=0\) at order twelve.

With the existing shallow \(h\) placements,
\(h^\top z_F=h^\top\operatorname{ev}(c(c-1)c^6)\),
since the two polynomials differ by \(c(c-1)P_5\).
At both exact moved fixtures these literal identities
are checked directly and both high reads are nonzero.
Using the optional tie in the construction does not
change the general derivation of the two gates.

## Replay

Requires Python 3, SymPy and FLINT. The only new
executable predecessor is the separated exact order-eleven
packet (patch SHA-256
303c86435543a0c32ab30877fd28e637488f512e63878f2916c64ee4d17e5c7a),
with the three prior pins stated there.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
