# Original real DIRK14 M6 (1,2): the nonclass shared core cannot be fifth-silent

**Scope.** Original real ordinary order-14 lower triangular
Runge–Kutta on 19 stages, full \(E_{11}\), actual M6
double gain, \((k,z)=(1,2)\), and zero numerical
\(bw\) pools. The
[original class-trace exclusion](../dirk14-m6-one-two-zero-bw-actual-core-class-exclusion/README.md)
leaves only a nonclass reverse-core clock \(\theta\)
equal to one of the two true forward-core labels,
with \(F_4=U_f\), \(f_5=3\) and nonlocal actual \(d\).
Let \(g\) span its actual local forward core.
We exclude the case where
\[
                         F_5|_\theta=\mathbb Rg .
\]
This works whether \(\theta\) is the first or
second true core clock. In particular the remaining
\(\theta\) must be headed and the genuine fifth
head multiplier \(L\) in \(F_5=U_f+\mathbb R(wL)\)
must have \(L(\theta)\ne0\). The headed,
fifth-active nonclass case and unrestricted width
19 remain open.

## 1. A prefix on which only one extra nonzero clock can enter the shared block

Write \(\sigma\) for the other true forward-core
clock. Its actual \(U_f\) line is a literal singleton
indicator \(e_\sigma\): the
[local class argument](../dirk14-m6-one-two-zero-bw-actual-core-class-exclusion/README.md)
applies since it is outside the reverse defect.
The two core labels are distinct and nonzero,
and the
[original two-core debut theorem](../dirk14-m6-invariant-fourth-two-nonzero-core-clocks/README.md)
places them at the first two distinct nonzero
physical clocks. The actual first \(\theta\) raw
has \(g_0\ne0\).

Choose \(a,b\) as the first two distinct nonzero
clocks on actual rows outside the entire
\(\theta\) block and outside \(e_\sigma\).
They exist: fixed proper positive ordinary pools
have actual ordinary-live raws, none on the
mask, and excluding \(\theta\) removes at most
one proper clock. These choices are strictly
after the first \(\theta\) raw. If \(\theta\)
is first nonzero, this is automatic. If
\(\sigma\) is first, before emergence of the
second distinct nonzero clock \(\theta\), every
same-\(\sigma\) raw has the actual cubic
\(h=Ac^2-c^3/3=\sigma^3/6\) by \(C(2)\),
since it sees only clock zero and \(\sigma\).
The only possible such \(\sigma\) raw is the
singleton mask. No nonzero outside nonmask
clock can therefore occur before \(\theta\).

Under the hypothesis, the original
\(Ae_\sigma\in F_5\) restricts on the
whole \(\theta\) block to \(k g\) for a
fixed scalar \(k\). This is the true
column tap to the literal other mask.
It need not be zero when \(\sigma\) is
first. On every actual \(\theta\) row
in the prefix through the debut of \(b\),
the only nonzero prior scalar inputs
are from clock \(\theta\), the actual
\(\sigma\) mask, and from the nonmask
clock \(a\). Let \(T_i\) be that row's
aggregate taps to the latter set of
physical \(a\)-rows (excluding the
\(\sigma\) mask even if \(a=\sigma\)).
All later input entries are zero by
physical triangularity. At the literal
first \(\theta\) row \(T_i=0\).

## 2. The cubic and quartic primitive brackets force the actual prefix to be one mask

Use the genuine scalar defects
\[
 H_j=Ac^j-c^{j+1}/(j+1),\qquad j=2,3,4 .
\]
On the \(\theta\) block each is a fixed multiple
of the actual \(g\), since \(H_2,H_3\in F_4\)
and \(H_4\in F_5\).
At any indicated \(\theta\) row \(i\), subtract
\(\theta^{j-1}(Ac)_i\) from \(Ac^j\) and use
\(Ac=\theta^2/2\) there. The exact equation is
\[
 (H_j)_i=
  \theta^{j+1}\left(\frac12-\frac1{j+1}\right)
  +(\sigma^j-\theta^{j-1}\sigma)\,k g_i
  +(a^j-\theta^{j-1}a)\,T_i .
\tag{1}
\]
The \(\sigma\) term is the actual tap, so (1)
holds in **either** chronology of the core
debuts, including when that tap is zero at the
first \(\theta\) row.

Subtract the exact \(\sigma\) term from both
sides. On the left the result remains a fixed
multiple of \(g_i\). At the literal first
\(\theta\) row, \(T_i=0\); its value therefore
calibrates that multiple to
\(\theta^{j+1}(1/2-1/(j+1))/g_0\).
Use the \(j=2\) equation to eliminate
\(g_i/g_0-1\) from the \(j=3,4\) equations.
This gives respectively
\[
\begin{split}
 a(a-\theta)(a-\theta/2)T_i&=0,\\
 a(a-\theta)(a^2+a\theta+\theta^2-9\theta^2/5)T_i&=0 .
\end{split}
\tag{2}
\]
Here \(a\ne0,\theta\) by its actual choice.
The first bracket would require \(a=\theta/2\)
if \(T_i\ne0\); the second bracket is then
\(-\theta^2/20\ne0\). Thus \(T_i=0\) at
every earlier \(\theta\) row, and \(j=2\) in
(1) gives \(g_i=g_0\). No later physical
\(\theta\) stage was included in these
advances or assumed to have that value.

On the principal prefix through \(b\), the
actual restriction of \(g/g_0\) is therefore
the literal indicator of the \(\theta\) rows
seen so far. The other mask is the exact
singleton \(e_\sigma\). The genuine grade-four
and grade-five hypotheses restrict causally
to this physical prefix by lower triangularity.
If the restricted fifth dimension is smaller
than three, enlarge its ambient space
arbitrarily to dimension three (the prefix
has both masks and both nonmask rows);
all required inclusions remain true.
The
[original two-indicator-mask determinant](../dirk-two-indicator-mask-one-fifth-direction-obstruction/README.md)
now applies to this very prefix and its
two distinct nonzero nonmask clocks \(a,b\).
That contradiction excludes the genuine
fifth-silent assumption. It does not claim
that the full nonclass \(\theta\) space can
be made a class quotient when it is fifth-active.

The replay verifies four exact parent manifests
and independently checks the elementary
nonzero bracket value in (2). There is no
new compiler result or unrestricted lower
bound asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
