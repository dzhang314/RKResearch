# A real strict dense-five head needs eight stages, and at eight its low frame is always full

A *dense-five head* here means any real strictly explicit stage
tableau with a truthful linear pure-polynomial decoder for **all
actual rooted derivative inputs through size five**. Neither an
ordinary order-six output nor a literal terminal nor any assumed
rank, nonzero clock, or distinct clock hypothesis is needed.
Then there are at least eight physical rows. At exactly eight,
the actual through-five rooted stage vectors span all eight
coordinates. Thus leaving a free unobserved high direction by
postulating a deficient low frame is not possible at width eight.

This is a statement about the dense-five head, not a stage lower
bound for arbitrary real ordinary ERK5, ERK11, or ERK12. It is
also independent of the
[ordinary-six dense-five closure](../erk12-beta-old-dense-five-complete/README.md),
whose initial class assumes a real ordinary-six output.

## A small true defect span is clock-invariant, or has only two labels

Let \(L\) be strict, \(c=L\mathbf1,\ C=\operatorname{diag}c\),
and \(W\) the actual span of all true through-five inputs.
The prescribed decoder restricts to a surjection
\(D:W\to\mathbb R[X]_{\le4}\), because the five actual
pure \(c^j\) decode to \(X^j\).
Write \(K=\ker(D|_W)\) for the *actual low kernel*, not an
arbitrary extension of the decoder to other physical data.
If there are fewer than eight rows, or if the width-eight
low frame is deficient, then \(\dim K\le2\).

Use the original nominal-zero rooted combinations
\[
             d=Lc-c^2/2,\qquad e=Lc^2-c^3/3,\qquad f=Ld .
\]
The low kernel contains \(d,Cd,C^2d,e,Ce,f,Cf\).
The first actual nonzero clock \(a\) has \(d=-a^2/2\ne0\)
and \(f=0\) at its coordinate, by chronological support.
Such a clock exists because the five pure polynomials are
independent. At most two distinct clock labels can carry
nonzero \(d\): three would already make
\(d,Cd,C^2d\) independent, by the actual Vandermonde.
If there are exactly two dirty labels then
\(K=\langle d,Cd\rangle\) is invariant under \(C\).

If only one label carries \(d\), then \(Cd=ad\).
If \(e\) or \(f\) is independent of \(d\), that vector and
\(d\) span \(K\); its clock multiple is a true through-five
kernel vector, so again \(CK\subset K\).
In the remaining case \(f\) is proportional to \(d\),
and the first dirty slot forces \(f=0\) identically.
Inductively all preceding clocks are \(0,a\) and satisfy
\(d_j=-a c_j/2\): then \(Ld=0\) gives \(Lc=0\) at the
next row, so its \(d_i=-c_i^2/2\). If \(c_i\ne0\) its
dirty label must be \(a\), continuing the induction.
Only two distinct clocks would make five pure powers
independent impossible. Hence \(K\) must be \(C\)-invariant.

## Clock-supported evaluators do not assume a full physical quotient

Decompose the physical vector space by actual distinct
clock label \(h\), and \(K\) into its intersections \(K_h\)
using diagonal invariance. This does **not** require
\(W\) itself to be \(C\)-invariant or all physical
coordinates to be spanned by the low words.
Let \(\mathbf1_h\) be the vector of ones supported at that
label. At least five labels satisfy \(\mathbf1_h\notin K_h\):
otherwise a nonzero polynomial \(p\) of degree at most four
vanishing at all such labels would give
\(p(c)\in K\), contradicting the truthful \(Dp(c)=p\).

For each such label, choose a dual row supported only there
that annihilates \(K_h\) and has value one on \(\mathbf1_h\).
On every actual low input it reads the true pure value
at \(h\), since a low input differs from its nominal
polynomial evaluated on \(c\) by an element of \(K\).
The literal first origin ensures the zero label is among
these supported evaluators. Each of at least four distinct
nonzero label evaluators has last physical support at
zero-based index at least four, by the true fourfold chain
\(L^4\mathbf1\) with nominal value \(h^4/24\ne0\).
Their supports are disjoint by distinct labels.
With at most eight physical rows there must therefore be
exactly eight, and the four nonzero last supports are
precisely indices \(4,5,6,7\).

Let \(h,t\) be the first two nonzero effective horizons;
their evaluators end at raw indices 4 and 5. Suppose a
linear combination of actual through-four inputs vanishes
on the first five physical rows and has nominal derivative
\(p\) of degree at most three. The literal origin and the
true \(h\) evaluator give \(p(0)=p(h)=0\).
The two actual primitive rows, evaluating \(\ell_h L\)
and \(\ell_t L\), are supported respectively on the first
four and first five rows. By true unary extension they
read \(I_hp=I_tp=0\). Thus \(I_X p\) has double zeros at
\(0,h\) and a further zero at \(t\), while its degree is at
most four. It must be zero. Linear duality would therefore
give a truthful dense-four decoder on those first five
physical rows.

But in any truthful dense-four decoder on five rows,
the four true pure powers leave at most a one-dimensional
low kernel. It contains \(d,Cd,Ld\). Its first nonzero
clock forces \(d\ne0\), \(Cd=ad\), and \(Ld=0\), exactly
as above. The same literal induction traps all clocks
at \(0,a\), contrary to the four pure powers. Thus the
assumption \(\dim K\le2\) is impossible.

It follows that the minimum is at least eight and that any
width-eight true dense-five head has full actual low span.
Sharpness comes from the previously published
[rational dirty-zero head](../erk-dense-five-first-clean-zero-clock/README.md);
the standalone replay here uses its literal eight rows,
recovers the full decoder frame with exact rational
elimination, and directly checks all 17 actual rooted
derivatives through size five. No upper bound of higher
ordinary order is inferred.

## Replay

Run `python3 -B verify.py` (only the standard library), then
`sha256sum -c MANIFEST.sha256`. The minimality and automatic
full-frame conclusions are the chronological proof above.
