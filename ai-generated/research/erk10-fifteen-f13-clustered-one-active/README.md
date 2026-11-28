# One supported grade-two label on the clustered six-site \(\mathbb F_{13}\) mesh

The hypotheses are those of the preceding
[clustered contact packet](../erk10-fifteen-f13-clustered-six-high/README.md):
ten high rows, all live physical scores, six distinct
nonzero high clocks, unique first reverse endpoint.
Here exactly one distinct ordinary ordinate \(a\) supports
the true grade-two defect \(\mathbf{u}\). This is a finite
\(\mathbb F_{13}\) result, not an unrestricted ring theorem.

## Forced grade-three basis

All grades through \(D_4\) are aggregate-exact as before.
\(D_2\) is spanned by \(\mathbf{u}\): \(K\mathbf{w}=Y
\mathbf{w}\) makes every length-two word defect a scalar
multiple of \(K(Y\mathbf{w})-Y^2\mathbf{w}/2\).
The paid rank-three cap and no-silent-plateau theorem now
give \(\dim D_3=2,\dim D_4=3\).

Let \(q=u/w\) denote normalized coordinates, using
\(L=\operatorname{diag}(\mathbf{w})^{-1}K
\operatorname{diag}(\mathbf{w})\). Write
\(\tilde{\mathbf{G}}=KY^2\mathbf{w}-Y^3\mathbf{w}/3\)
and \(\tilde{\mathbf{H}}=K\mathbf{u}\).
Since \(Y\mathbf{u}=a\mathbf{u}\), the new grade-three
directions are exactly the classes of these two vectors.
The first ordinary row must be at \(a\): its second nominal
read cannot come from the endpoint, so \(q_a=-a^2/2\ne0\).
There \(\tilde G/u=2a/3\), \(\tilde H=0\).
Thus the two quotient representatives
\(\tilde{\mathbf{G}}-(2a/3)\mathbf{u}\)
and \(\tilde{\mathbf{H}}\) are both zero at the first
ordinary row and proportional elsewhere.

In fact \(\tilde{\mathbf{H}}\ne0\). Otherwise consider
the first possible nonzero part of the other quotient.
Before it, a repeat at \(a\) must have the same ratio \(q_a\)
since the zero \(\mathbf{q}\)-read makes its total
\(a\)-tap zero. A new ordinate with \(q=0\) and only earlier
\(a\)-donors is impossible by its nominal \(y^2/2\).
This also holds at the proposed first nonzero quotient
row when the \(\mathbf{q}\)-read is zero: it is forced to
be another \(a\) with \(q=q_a\) and has zero primitive
quotient. That contradicts rank two. We can therefore take
\(\mathbf{v}=K\mathbf{u}\) as the new grade-three
basis vector.

## Exact first-contact scalar coordinates

Let \(b\) be the ordinate of the first physical nonzero
\(\mathbf{v}\) coordinate; \(b\) may equal \(a\).
Before that point there are only \(a\)-copies, with \(q=q_a\).
At the first \(b\) all earlier ordinary taps have total
\(S=(b^2/2+q)/a\). The true normalized \(\mathbf{v}\)
value is \(q_a S=-a(b^2/2+q)/2\ne0\).
When \(b\ne a\) one has \(q=0\); when \(b=a\) any \(q\ne
q_a\), including zero, is considered. The actual scalar
reads at this row give
\[
\begin{split}
 \tilde{\mathbf{G}}&=(2a/3)\mathbf{u}+\beta\mathbf{v},
       \qquad \beta=-2+\frac{4b}{3a},\\
 \zeta&=\frac{b^2}{a}-2a .
\end{split}
\]
Here \(\zeta\) is the ratio of
\(\tilde{\mathbf{J}}-(a^2/2)\mathbf{u}\) to
\(\mathbf{v}\) on that row, where
\(\tilde{\mathbf{J}}=KY^3\mathbf{w}-Y^4\mathbf{w}/4\).
For \(b=a\), the factors \(a^2/2+q\) cancel in both ratios;
for \(b\ne a\), substitution of \(q=0\) gives the same
formulas. Neither asserts that the next dormant stage or
copy is distinct.

There is one new grade-four direction modulo \(D_3\).
Take its representative \(\mathbf{r}\) vanishing at
the first \(a\) and first nonzero \(\mathbf{v}\) row
by subtracting its two \(D_3\) coordinate directions.
The three generators of the new quotient give
\[
 \begin{split}
 Y\mathbf{v} &= b\mathbf{v}+\epsilon\mathbf{r},\\
 K\mathbf{v} &= \delta\mathbf{r},\\
 \tilde{\mathbf{J}} &=(a^2/2)\mathbf{u}+
                         \zeta\mathbf{v}+\alpha\mathbf{r} .
 \end{split}
\]
For the second equality the first nonzero \(\mathbf{v}\)
row reads only zero \(\mathbf{v}\) predecessors.
The other old coefficients follow from the two anchors
above. These three residuals vanish through the first
nonzero \(\mathbf{v}\) row, and generate \(D_4\) modulo
\(D_3\): marks contribute \(Y\mathbf{v}\), unary
transport contributes \(K\mathbf{v}\), and the new
nominal primitive error is \(\tilde{\mathbf{J}}\).
In particular \((\epsilon,\delta,\alpha)\ne(0,0,0)\).

## Finite chronological test, with genuine slope choice

The predecessor columns now are \(1,y,y^2,y^3,q,v\)
using score-divided coordinates \(q,v,r\); the six
physical reads are
\[
 \left(y,\ y^2/2+q,\ y^3/3+(2a/3)q+\beta v,\
 y^4/4+(a^2/2)q+\zeta v+\alpha r,\ v,\ \delta r\right),
 \qquad (y-b)v=\epsilon r .
\]
There is no assumption of a numerical conditioning tolerance
or higher stage-order equation.

Before the first nonzero \(\mathbf{r}\) row, the
projective direction is not pre-scanned. Solve the lower
reads together with explicit unknowns for the corrected
\(y^3\) and \(v\)-reads \(j,d\). For any such true row,
the candidate direction is obtained directly from
\(((y-b)v,d,j)\): if it is zero the row remains \(r=0\);
otherwise the first nonzero value is \(r\) and dividing
by it fixes the three homogeneous coefficients for later
rows. The affine projection retains every value actually
possible from previous taps. After fixing the direction,
the code uses the genuine six reads and the same marked
relation. This is often cheaper than scanning a projective
plane and particularly useful when searching for positive
finite-field coefficients.

At a singleton the three ratios must vanish, by pooled
exactness and live score. At each completely placed pool
the admissible score vectors are exactly the nonzero
solutions to the conserved mass and three weighted
zero-defect sums for \(q,v,r\).
The additional two grade-five contacts are
\[
    LY^4\mathbf{1}-Y^5\mathbf{1}/5,\quad
    L\mathbf{r} .
\]
The former is the length-five primitive error; the latter
is transport of the paid grade-four line. At the first
reverse endpoint both are zero. Therefore four positive
moment equations require both sets of pooled values on
the five ordinary sites to be scalar multiples of the
same \(\gamma_y\) cofactor from the preceding packet.
The exact finite mask intersects the affine possibilities
for the two common scalar coefficients, dropping only
conditions at still incomplete pools. It loses no
possible live ordered tableau.

The enumeration ranges over all compositions of the
four repeated slots among the five interior ordinates,
all eligible \(a,b\), all initial repetitions of \(a\)
and every next compatible physical row. Repetitions
that would use every \(a\)-copy before seeing a different
ratio are impossible from \(q_a W_a\ne0\).
There must be a future \(b\)-copy after the first nonzero
\(v\) by zero pooled \(v\). This handles \(b=a\) and
\(b\ne a\) in the same replay.

## Exact result

The complete one-active run has 375 eligible ordered
multiplicity/first-label strata, testing 1,200 prefixes ending
at row 3, 7,200 at row 4, 31,376 at row 5 and 358,590 at
row 6. **No prefix reaches the seventh row.** This includes
all available affine nullspace choices in the active and new
defect ratios and all live score splits at completed pools.
No actual order-ten witness or 13-adic lift is obtained.

Replay with the standard-library profile/contact API from the
preceding packet:

    python3 -B audit.py ../erk10-fifteen-f13-clustered-six-high
    sha256sum -c sources.sha256

The scalar quadrature support and masses have a separate
portable native Lean certificate. The structural short-word
proof and this finite prefix enumeration are mathematical
and exact computational work, not a native HasOrder conclusion.
