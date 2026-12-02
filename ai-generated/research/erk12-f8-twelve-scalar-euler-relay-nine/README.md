# Literal 20-stage real order nine with twelve distinct scalar labels

This is a real **exact ordinary-order-nine control**, not an
improved ERK12 upper bound. It realizes a different stage
allocation from the ten- and eleven-scalar constructions:
eight canonical dense-five forward rows, twelve distinct
physical scalar abscissae, and two strictly chronological
equal-opposite old pairs at \(0,a\). There is no rough scalar
twin. The old \(a\) is an earlier Euler read at the same physical
reverse clock as the late scalar receiver \(L\).
The row count after two old and two scalar folds is
\(8+4+12-4=20\). The last scalar is a literal old-Euler copy
in this control. Its available independent degree-six variations
when further low conditions are imposed are a separate question.

## First actual cubic compatibility

In physical reverse coordinates \(T\), take the ten nonendpoints
in the order old Euler-at-\(a\) then nine singletons:
\[
 (a,T_1,\ldots,T_9)=(1/8,3/10,4/5,21/73,6/7,9/13,2/5,7/10,5/8,2/19).
\]
The scalar receiver matching \(a\) is later than all nine
singletons. Adjoin \(0,1\), and use the actual cardinal weights.
The distinct twelve labels integrate through degree eleven
exactly by direct interpolation, with all weights live.
Let \(Y=T/a\), \(y_i=T_i/a\), and
\(g_i=\int_0^1 T(T-1)\prod_{j\ne i}(T-T_j)\,dT\) on the
ten nonendpoints. The desired genuine quadratic defect is
\[
                 H_i=-\frac{g_0[1+k(y_i-1)]}{2g_i},
                 \qquad H_0=-1/2 .
\]
The old a row only reads the origin, so its actual \(d\) value
is indeed \(-1/2\). All regular nonendpoint \(H_i\) below are
outward separated from zero by more than \(0.13\).

For the first true singleton \(s=y_1\), the only nonorigin
tap is onto the actual old Euler read; the actual
\(\mathcal LY\) equation fixes that tap to \(s^2/2+H_s\).
Hence the original pure and defect cubic outcomes at \(s\)
determine two true affine functions \(E,F\), by
\[
 \begin{split}
 E(1)&=2/3,\quad E(s)=(\mathcal LY^2(s)-s^3/3)/H_s,\\
 F(1)&=0,\quad F(s)=\mathcal LH(s)/H_s .
 \end{split}
\]
At \(u=y_2\) solve the real two-tap \(Y,Y^2\) frame on old \(a\)
and the first singleton \(s\). Its required readings are
\(u^2/2+H_u\) and \(u^3/3+H_u E(u)\). The remaining original
cubic debt is \(\mathcal LH(u)=H_u F(u)\).
An independent exact rational-polynomial computation
gives its numerator, up to a live denominator, as
\[
 217737558700489 k^3+30591522498489460 k^2
          +41798908044472309 k+14320321996486350 .
\]
The corresponding denominator is a nonzero constant times
\(7k+5\); this pole is not a cubic root. All three simple
real roots are isolated by exact rational sign brackets.
Choose \(k=-0.657801630307446\ldots\). Arithmetic takes place
in the exact irreducible cubic field, and the real place is
fixed by its rational bracket. The three-input frame
\(Y,Y^2,H\) is guarded invertible on the first three actual
nonorigin donors \(a,s,u\). Every later ordinary row uses
this frame to pay the unchanged three original targets
\[
          y^2/2+H_y,\quad y^3/3+H_y E(y),\quad H_y F(y).
\]
The origin tap completes every actual clock. The late scalar
\(L\) reads only the old origin, exactly like the old \(a\).
Thus its true words, not just their nominal polynomials,
match the old \(a\) through five (and in this control further).
The replay independently enumerates all 62 nonconstant
reverse words and the constant. It checks the exact global
quadratic/cubic profiles; through five only the displayed
early cells and the old/L equality are asserted.

## Literal 24 to 20 and actual elementary weights

The forward head is the pinned exact canonical dense-five
eight-row decoder at \(\theta=8/3\). The original pivots,
both endpoint decoder values and the literal \(I_1D_F\)
last forward row are checked. Use the actual old pairs and
the actual signed transpose \(\Lambda^{-1}R^\top\Lambda\)
of the physical reverse rows \(R=a\mathcal L\), then the
literal \((I-TE)D_F\) attachment. The scalar endpoints
and the negative old columns have zero outgoing reads in
this fixture. The old negative origin folds into the scalar
origin, and the old negative \(a\) folds into \(L\).
The two scalar endpoints coincide respectively with the
literal first and last forward stages. All equalities are
checked on original physical rows after accumulating earlier
folded columns, not inferred from equal abscissae. The
result has exactly twenty distinct strict chronological
rows and the displayed actual abscissae. The first forward
endpoint and the last truthful forward endpoint are not
duplicated scalar rows in the final tableau.

Both independent original rooted ordinary checks evaluate
all 486 elementary weights through order nine exactly:
one by leaf graft with vector recursion, the other by
partitions of unordered child multisets and a separate
stage-scalar recursion. At order ten both literal recurrences
agree on the first failed tree in the scan,
\([[][][][[][][][][]]]\), whose elementary-weight defect is
\(0.0001467544082223\ldots>0\) by exact field arithmetic and
outward real separation. Thus the method has exact ordinary
order nine, not ten or twelve.

## Reproduce

Python 3, SymPy, python-flint. Set RK_RESEARCH_DIR to the
parent ai-generated/research folder containing the pinned
canonical forward source when copying this packet by itself.
~~~sh
set -o pipefail
python3 -B gate_identity.py | cmp - gate_identity.log
SYMPY_GROUND_TYPES=flint python3 -B ordinary9.py | cmp - ordinary9.log
sha256sum -c MANIFEST.sha256
~~~
No external numeric solver is required; the polynomial
isolation, actual columns and two rooted checks are exact.
