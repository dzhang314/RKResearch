# One literal indicator and one localized core line cannot have just one additional fifth direction

## Precise statement

Work over a characteristic-zero field. Let \(A\)
be lower triangular, \(c=A1\), and \(Ac=c^2/2\).
Let the first two distinct nonzero physical
clocks be \(\sigma,\theta\), in either order.
Assume the genuine two-dimensional fourth
defect space \(U\) has the following form:
\[
                U=\mathbb K e_\sigma+\mathbb K g ,
\]
with the literal singleton indicator \(e_\sigma\)
at its actual first raw at clock \(\sigma\),
and \(g\) supported on the block of clock
\(\theta\), nonzero at the actual \(\theta\)
debut. The entries of \(g\) are not assumed
equal or even nonzero elsewhere in that block.
Assume one further fifth direction, namely
\(U\subset W,\ \dim W=3\), with the actual
low identities
\[
\begin{gathered}
 H_j\coloneqq Ac^j-c^{j+1}/(j+1),\\
 H_2,H_3,AH_2\in U,\qquad AU\subset W,\qquad H_4\in W .
\end{gathered}
\tag{1}
\]
Suppose there are at least two distinct
nonzero clocks on nonmask rows outside
the entire \(\theta\) block and the literal
\(e_\sigma\) mask. Then these hypotheses
are impossible. The proof handles a repeated
numeric \(\sigma\) on a nonmask row. No
class algebra at \(\theta\) or quotient of
the physical matrix is assumed.

## 1. The actual first outside row measures the fourth-error coefficient

Choose \(a,b\) to be the first two distinct
nonzero clocks on those outside nonmask rows,
retaining their physical chronology.
They follow the \(\theta\) debut: if \(\theta\)
is first nonzero this is immediate; if
\(\sigma\) is first, every same-\(\sigma\) raw
before the second distinct nonzero clock
has \(H_2=\sigma^3/6\) by \(C(2)\), and
hence belongs to the literal singleton mask.
No new nonzero clock could precede the
second debut.

We aim to show \(g\) is actually constant
nonzero on all \(\theta\) rows through \(b\).
At the row of clock \(a\), the only possible
nonzero scalar input labels are \(\theta\),
the singleton mask \(\sigma\), and its own
clock \(a\). All discrepancies \(H_2,H_3\)
are zero at that actual row. Let \(A_{a,\sigma}\)
denote its literal tap to the singleton mask;
this notation refers to actual rows, not
a same-clock sum.

If \(Ae_\sigma\in U\), then \(A_{a,\sigma}=0\).
The pure cubic primitive of \(x(x-\theta)(x-a)\)
there gives \(a^3(2\theta-a)/12=0\), so
\(a=2\theta\). Also \(Ae_\sigma|_\theta\)
is proportional to \(g\). The calibrated
quadratic/cubic argument below shows that
all \(g\) amplitudes on \(\theta\) remain
constant through \(b\) in this case; no
fifth direction is needed for that step.

Otherwise \(Ae_\sigma\) spans \(W/U\), so
let \(\gamma\) be defined by the genuine
congruence \(H_4-\gamma Ae_\sigma\in U\).
The literal \(A_{a,\sigma}\ne0\). Indeed,
if it vanished the same cubic primitive
would give \(a=2\theta\); then
\(x^2(x-\theta)(x-a)\) has zero discrete
read at \(a\) but nonzero primitive
\(a^4(5\theta-3a)/60\). This contradicts
the zero quartic discrepancy at \(a\)
from \(H_4-\gamma Ae_\sigma\in U\).
This earns the nonzero physical pivot
before any cardinal denominator is used.

If \(a\ne\sigma\), all three labels
\(\theta,\sigma,a\) are distinct and nonzero.
On the actual row of \(a\) the three
positive scalar moments give the pure
cardinal tap
\[
 A_{a,\sigma}=
 \frac{a^3(2\theta-a)}{12\sigma(\sigma-\theta)(\sigma-a)}.
\tag{2}
\]
Thus \(2\theta-a\ne0\). Integrate the
monic quartic \(x(x-\sigma)(x-\theta)(x-a)\)
at \(a\). Its actual discrete read is
zero, so its primitive is
\(-\gamma A_{a,\sigma}\). Hence
\[
 \gamma=-\frac{(-3a^2+5(\sigma+\theta)a-10\sigma\theta)
              \sigma(\sigma-\theta)(\sigma-a)}
                    {5(2\theta-a)} .
\tag{3}
\]
If \(a=\sigma\), no cardinal division
by that collision is permitted. The
same pure cubic test forces \(a=\sigma=2\theta\).
Its clock multiple again has nonzero
primitive \(a^4(5\theta-3a)/60\), so
\(\gamma\ne0\).

## 2. Calibrate at the first actual theta raw, then compare the principal prefix

At any actual \(\theta\) row \(i\) through \(b\),
the only possible earlier nonzero clocks
outside \(\theta\) are the singleton mask
\(\sigma\) and nonmask rows at \(a\).
Write \(s_i=A_{i,\sigma}\) for the
singleton tap, and \(T_i\) for the
aggregate of the nonmask \(a\)-taps.
This keeps those columns separate even
in the numeric coincidence \(a=\sigma\).
For \(j=2,3,4\) put
\[
 C_j=\theta^{j+1}\left(\frac12-\frac1{j+1}\right),
 \qquad B_j(x)=x^j-\theta^{j-1}x .
\]
Subtracting \(\theta^{j-1}(Ac)_i\)
from \(Ac^j\) gives
\[
           (H_j)_i=C_j+B_j(\sigma)s_i+B_j(a)T_i.
\tag{4}
\]
At the first true \(\theta\) row indexed
by \(0_\theta\), \(T_{0_\theta}=0\).
Put \(\widehat g_i=g_i/g_{0_\theta}\)
and \(S_i=s_i-\widehat g_i s_{0_\theta}\).
The two equations \(H_2,H_3\in U\),
calibrated at that **actual** row, give
\[
        C_j(\widehat g_i-1)=
             B_j(\sigma)S_i+B_j(a)T_i
                  \qquad(j=2,3).
\tag{5}
\]
No equality with a future raw was used.

If \(Ae_\sigma\in U\), then \(S_i=0\).
Eliminating \(\widehat g_i-1\) in (5)
gives \(a(a-\theta)(a-\theta/2)T_i=0\).
Here \(a=2\theta\), so \(T_i=0\) and
\(\widehat g_i=1\) throughout the prefix.

If \(Ae_\sigma\notin U\), the third
calibration is that of actual
\(H_4-\gamma Ae_\sigma\in U\):
\[
        C_4(\widehat g_i-1)=
             (B_4(\sigma)-\gamma)S_i+B_4(a)T_i .
\tag{6}
\]
The determinant of the three columns
in (5)–(6) (ordered constants, singleton
taps, nonmask aggregate) equals
\[
    \frac{a\sigma\theta^3(\sigma-a)(\theta-a)^4(\sigma-\theta)}
                    {10(2\theta-a)}
\tag{7}
\]
when \(a\ne\sigma\), upon the **exact
first-row** substitution (3).
Every factor here is nonzero by the
already stated, earned clock and pivot
guards. If \(a=\sigma=2\theta\), the
same determinant formed without that
substitution is \(\gamma\theta^6/2\ne0\).
In either case \(\widehat g_i=1\)
on all actual \(\theta\) raws through
\(b\).

Thus on the true principal prefix through
\(b\), \(g/g_{0_\theta}\) is exactly the
indicator of the \(\theta\) block seen
so far. Together with \(e_\sigma\) this
is the genuine two-mask situation. The
low identities restrict causally to that
principal prefix; if needed enlarge
the restricted \(W\) to dimension three
without changing the inclusions.
The
[two-indicator-mask primitive obstruction](../dirk-two-indicator-mask-one-fifth-direction-obstruction/README.md)
applies to the **same physical** two
nonmask clocks \(a,b\), giving the
contradiction. No statement about
\(g\) after this prefix, and no
multiplicativity of a nonclass trace, was
needed.

The determinant replay expands both
identities in characteristic zero; in
(7) the first column is scaled by
60 and the second by \(5(2\theta-a)\),
so the identity is polynomial before
testing. The independent direct backend
uses rational primitive samples and a
complete integer grid of 12 points per
variable for the distinct-clock identity
of total degree at most 11. The repeated
minor after multiplying its first column
by 60 is a polynomial of total degree
at most seven in \(\gamma,\theta\), checked
on eight points per variable. This is
exact polynomial interpolation, not a
numerical scout. No compiler is involved.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
