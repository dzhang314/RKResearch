# A held single univariate reverse check for second clean at raws 9–11

**Exact scope.** Use the
[original early-second-clean theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-early-second-clean-explicit/README.md)
in the real width-twenty moving weighted literal-origin regular
DIRK14 chart. The second proper clean \(t\) must be physical raw
9, 10 or 11. There the already proved original diagonal necessity
gives \(R_G(t)=\int_t^1G(X)\,dX=0\).
This checker tests only that added scalar condition on the
[previous exact receipt](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-scalar-adjudication/receipt.json).
It does not rerun the scalar resultant, factor it, or isolate
any real roots. No check or outcome is part of the held source.

## Exact numerator with no new clock denominators

Use the [pinned guarded normalization](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-guarded-resultant-cap/README.md):
\[
 K(a,X)=\sum_{i=0}^6 k_i(a)X^i
     =\frac{H(X)L_7(a)-H(a)L_7(X)}{X-a},\qquad
 K(a,t)=0.
\]
The first quotient is polynomial, with integer coefficients and
\(k_6=-3432H(a)\); it is constructed by monic synthetic division.
On the actual guards \(L_7(a)\ne0,\ t\ne a\), we have
\(K(a,X)/(X-t)=L_7(a)G(X)\).
Use the following integer polynomial even **before** specialization:
\[
 S(a,Y)=60\int_Y^1\frac{K(a,X)-K(a,Y)}{X-Y}\,dX
     =\sum_{i=1}^6 k_i(a)\sum_{j=0}^{i-1}
           \frac{60}{i-j}\,Y^j(1-Y^{i-j}) .
\tag{1}
\]
The divided difference is polynomial and the fixed integer scale
clears all coefficients; both degrees are at most six. Its
\(Y^6\) coefficient is \(-147 k_6(a)\). At the paid root \(Y=t\),
(1) equals \(60L_7(a)R_G(t)\). There is no inversion of
\(t-a,\ t-1\), a diagonal, an ordinary weight, or a variable
denominator in the new condition. In particular \(t=1\) is
not discarded by any representation.

The authenticated prior receipt has exactly one joint block:
its monic squarefree \(a\) polynomial \(E\) has degree 60,
the monic \(t\)-gcd is **ascending** \([T_0(a),1]\), and it
reports exactly 18 real first clocks and 18 ordered pairs.
Thus the sole graph is \(T=-T_0\bmod E\), not the constant
coefficient \(T_0\). The old guard and interval adjudications
are inherited. Every actual pair in scope gives \(E(a)=0\),
\(t=T(a)\). Consequently the only requested elimination is
\[
            \gcd_{\mathbb Q[a]}\bigl(E,\ S(a,T(a))\bmod E\bigr).
\tag{2}
\]
This has degree at most 60. A unit excludes the entire paid
18-pair support **only at raws 9–11**. A positive-degree gcd
is retained as OPEN, with its coefficients, without a new
real-root count or any liftability assertion.

## Exact replay contract

The checker authenticates the two theorem manifests, the
guard-source manifest, and the old result and receipt bytes.
It checks the exact old block format and counts, and builds
\(K\) from the shifted Legendre coefficients with a coefficientwise
multiply-back. In the same quotient ring it checks the inherited
forward mask \(420P(a,T)=0\) and independently obtains \(S\) in
two ways: polynomial (1) by Horner, and division of \(K(a,X)\)
by \(X-T\) with zero remainder and coefficientwise multiply-back,
then direct primitive integration of that quotient. Those
two reverse residues must agree. The one characteristic-zero
extended gcd in (2) must be monic and pass both exact divisor
multiply-backs and its Bézout equality. A zero reverse residue
keeps the whole block, with trivial Bézout. No additional guard
factor is removed. No modular degree or specialization guess
is used.

Run only after review, using one Python-FLINT thread, 30 seconds
wall time and 384 MiB process address space. The receipt input
is capped at 64 KiB, polynomial registers at degree 120 and
1,048,576 bits per rational numerator or denominator, modular
ring reductions at 48, final extended gcd at one, and stdout
at 1 MiB. The fixed source has no resultant, subresultant
scan, Sturm call, or candidate list. A cap, dependency or exact
identity failure is no result. Report a successful unit only
after verified replay; no statement for raw 12 or later follows.
