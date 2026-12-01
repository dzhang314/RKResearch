# The two-between \(s=3/2\) resonance forces both actual \(p\) copies to be clean

Consider the prospective seven-old
dense-F8 rough-twin architecture
with two truly unshared receivers
\(s,u\) between the two actual
\(p\) copies in reverse chronology:
\[
                 (0,a,b)\ ;\ p_1,s,u,p_2,t,r,\ldots .
\]
Keep the original cubic decoder
at \(0,\ell_p,t,r\), genuine
cubic rank six on the seven old
coordinates, distinct live
nonzero labels \(a,b,p,t,r,s,u\)
except the two raw copies of
\(p\), and nonzero pool fractions.
Normalize \(p=1\) locally.
The prospective scalar resonance is
\(s=3/2\), and \(s\) is
truly cubic with a pure original
cubic primitive action:
its actual \(Cd\) read vanishes,
where \(d=Lc-c^2/2\).
These conditions are low-level
and do not need any final forward
head or endpoint normalization.
They force \(\,d_{p_1}=d_{p_2}=0\).
Thus this formal resonance
does not describe genuinely
quadratic-rough raw \(p\) twins,
irrespective of its apparently
free second sensor tap.
It does not exclude cubic-clean
twins with genuine fourth-grade
distinction, other resonances,
or width 20 generally.

## A direct actual proof, with no old pivot divided out

The true first old rows are
strict with
\[
 d_a=-a^2/2,\quad d_b=ax-b^2/2,\quad x=L_{b,a}.
\]
The actual cubic rank six and
true decoder imply
\(Ld=dJ(c)\) on the seven old
rows for an affine \(J\):
the old cubic zero-decoder
space is precisely spanned by
\(d,Cd\).
The rank of these latter vectors
is two in the rough branch at
the distinct dirty \(a,p\);
if \(p_1\) is already clean
and \(p_2\) is likewise clean
by the live average, the desired
low statement already holds.
If \(d_b=0\), the alias at
\(b\) would give \(x d_a=0\),
hence \(x=0\), incompatible
with \(d_b=-b^2/2\).
Thus \(d_b\ne0\) in the rough
branch.

The true \(s\) row has only the
actual predecessors \(0,a,b,p_1\).
Write \(\lambda_a,\lambda_b\)
for its actual two old dirty taps.
Since \(s=3/2\), its actual
moments \(L_s c=s^2/2\) and
\(L_s c^2=s^3/3\) are equal.
The difference on \(p_1=1\)
is zero. Also \(L_s d=L_s Cd=0\)
by the genuinely clean cubic
value and the pure \(s\) action.
Their difference on \(p_1=1\)
is zero as well. This gives
\[
 \begin{pmatrix}
   a(a-1)&b(b-1)\\
   (a-1)d_a&(b-1)d_b
 \end{pmatrix}
 \binom{\lambda_a}{\lambda_b}=0 .
\]
If either tap were nonzero,
both would be nonzero, since
\(a,b\ne0,1\).
The determinant would then
force \(d_b=b d_a/a=-ab/2\),
i.e. actual \(d=-ac/2\)
on the first three old rows.
Its true \(Ld\) at \(b\)
sets \(x=b(b-a)/(2a)\);
from \(J(a)=0\) and
\(J(b)=x d_a/d_b\) this gives
\(J(Y)=(Y-a)/2\).
The actual \(p_1\) row on
those three old predecessors
therefore has
\[
       -\frac a2(d_{p_1}+1/2)
                        =\frac{1-a}{2}d_{p_1},
\]
forcing \(d_{p_1}=-a/2\).
Thus \(d=-ac/2\) on *all*
four actual predecessors of
\(s\). It would give
\(L_s d=-a s^2/4\ne0\),
a contradiction.

Consequently the two actual
dirty taps of \(s\) are zero.
Its actual \(p_1\) coefficient
is \(s^2/2=9/8\), and the
true \(d\) null forces \(d_{p_1}=0\).
The weighted true \(p\) average
with nonzero second fraction
then gives \(d_{p_2}=0\).
This argument does not divide by
an old first-four/six pivot,
does not remove any exterior
branch, and does not assume
that the useful future \(u\)
tap is zero.

## Independent regular formula and its denominator

For comparison, in the regular
symbolic first-\(p_1\) solve
for arbitrary \(s\), the
pure \(s\) read gives
\[
 x=\frac{sb(a-b)}{s(a^2-2a)+3a^2}.
\]
Substituting it into the two
actual causal cubic aliases
at \(p_1\) gives
\[
 d_{p_1}=
 -\frac{a(2s-3)(bs+3b-2s)}
        {2(-3abs-9ab+2as^2+6as+2bs^2+6bs-6s^2)}.
\]
The original coefficient pivot
at \(s=3/2\) is exactly
\[
 \frac{-2ab(a-1)(a-b)(b-1)}
                   {(3a-2)(3b-2)}.
\]
In a literal clean \(p_1\) continuation,
\(a=2/3\) would force an actual
\(3/4\) tap on \(a\) alone
among the nonzero clocks
by the \(c,c^2\) moments,
contradicting \(L_{p_1}d=0\).
If \(b=2/3\) the same argument
uses \(d_b\ne0\).
Thus both denominators are
guarded in that regular solve.
The direct geometric proof
above excludes the rough
branch even without relying
on these regular rearrangements.

## Replay

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
