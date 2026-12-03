# An exact four-read old-grade-nine point, with an independent literal failure

This is an exact real **partial old block** in the
[five-measured cubic degree-eight chart](../dirk14-degree-eight-five-measured-double-dirty-cubic/README.md).
The three original size-nine reads \(A(cd),A(c^2U),\rho_7\)
and a fourth original read \(A\rho_6\) satisfy the
three-mode measured Jacobi condition. **Not every original
size-nine read does**: the independent literal \(A(Ad)\)
condition fails strictly. This is neither a grade-nine
completion of the old trace nor an ordinary order-fourteen
tableau. There are no new weights or new reverse rows here.

## Real simultaneous marked root

The two dirty old receivers and the five measured
indices are as in the independently checked predecessor.
Use its exact first ten and reflected scale \(\lambda\).
As before \(f,r,u\) are the unscaled eleventh,
twelfth and thirteenth clocks. Define the actual rows
at \(r,u\) by its two thirteen-column solves on
scalar \(P_6\) and the true \(F_7\) basis, with the
actual quotient \(q\delta/q\) and the required live
size-eight marks. The targets and coefficients in
these solves do not depend on the extra dirty eleventh's
self; its scalar and full \(F_7\) inputs remain fixed
once these low targets are fixed.

For this chart the proposed original size-nine traces
are in
\[
             (X-1)\langle J_6,J_5,XJ_6\rangle .
\]
This is the Jacobi target, for example when the
ordinary fold forces a common degree-eight trace
on the needed measured and new sites. The
functional \(\mathcal L\) takes the three-mode
interpolant at the first three proper measured
old sites minus the actual value at the fourth.
Its three-column pivot is checked on the full
box. The first three equations are
\[
                 \mathcal L(A(cd))=0,\quad
                 \mathcal L(A(c^2U))=0,\quad
                 \mathcal L(\rho_7)=0 ,
       \qquad \rho_j=A c^j-c^{j+1}/(j+1)
\]
in unscaled old coordinates consistently.
These are evaluated on the actual row coefficients
and true profiles, not on an idealized old output.

At the exact rational center displayed in the replay,
of approximate coordinates
\((1.0463832005711361,.22540845451900379,1.3105762662540310)\),
use the common radius \(10^{-55}\).
The replay differentiates the literal linear solves:
if \(A v=b\), it uses \(A v'=b'-A'v\)
with guaranteed nonzero pivots. For the fixed
rational inverse-Jacobian preconditioner \(C\)
it encloses the entire derivative of the
three-equation map \(I-C G\) in sup norm below
\(1/4\), and its displacement at the center
below half the radius. Thus the exact map
\(x\mapsto x-CG(x)\) is a contraction into this
box, giving a genuine common zero. The true
tap into the dirty eleventh stays in
\((.4295,.4296)\), its genuine height in
\((.0893,.0895)\), every unscaled dirty-clock
gap exceeds \(.017\), and all four proper
measured marks are strictly live.

## The fourth paid read and the missing actual axis

The original eleventh row with its true self \(\sigma\)
is affine in \(\sigma\): solve its same earlier
\(P_5+F_6\) square after subtracting the specified
self inputs. Hence only the eleventh coordinate of
the actual input \(\rho_6\) changes among all
thirteen rows, while the measured receiver rows
remain unchanged. The original fourth output
\(\mathcal L(A\rho_6)\) is therefore affine with
strict slope in \((1.3808,1.3810)\cdot 10^{-5}\).
Selecting its unique exact zero gives the actual
\(\sigma\in(-92.83,-92.81)\).
All the earlier actual rooted grades remain paid
by the low solve; the replay evaluates all 200
original profiles through size eight as well as
the four selected grade-nine reads and the
actual decoder ranks.

For the last point write \(\Lambda(v)=\mathcal L(Av)\).
It kills \(F_7\) by the old size-eight marking,
as well as \(cd,c^2U,\rho_6\) by their three
exact input tests. The paid input space has rank
eight: \(F_7,c^2U,\rho_6\) already give eight live
pivots, but \(\Lambda\) is nonzero on the actual
\(F_8\) as witnessed below. The old \(F_8\) has
rank at most nine: the first eight have their
physical zero origin; the two dirty extensions
add at most one each; the three marked added
rows are assigned the same genuine size-eight
multiplier and so do not increase rank.
Here actual \(Ad\) supplies a ninth independent
input, since
\[
                    \Lambda(Ad)
                       \in(-.00056365,-.00056364).
\]
Thus the prior natural list with \(\rho_6\) is **not**
a basis on this root, despite being a basis on the
independent baseline. There is no inference about
rank from small residuals of the contracted equations.

The independent literal failed tree is the double
unary extension of the size-seven tree whose
children are three leaves and a two-leaf bush.
Its true size-nine deviation has projected residual
\(\mathcal L(A(Ad))\) because the scalar and other
terms are the already paid \(\rho_7\) and
\(A\rho_6\) reads. The replay constructs that actual
tree from the final literal matrix and independently
checks the same strict failure. This is a failed
**original** high test on the certified four-read
fixture, not a numerical fit diagnosis.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
