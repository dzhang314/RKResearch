# Three live height labels cannot give the required degree-seven old bank

This is a real old-decoder obstruction, not a general DIRK14 lower
bound. Keep a literal lower triangular old block with initial
clock zero, true $C(2)$, and height $h=Ac^2-c^3/3$. Let $F_j$
be the original rooted stage discrepancy span through size $j$.
Assume $\dim F_6=3,\dim F_7=4$, and require independent physical
feature rows on $P_7+F_6$. Suppose **exactly three distinct
numerical labels** have nonzero $h$ somewhere in their fibre.
Then there cannot be two distinct proper zero-height rows.
In particular the degree-seven fold with five literal proper-or-origin
quiet coordinates is impossible in this slice. No ordering by
numerical clock value or sign of a tap is assumed.

By actual leaf padding, $hP_2\subseteq F_6$, and its rank is
three by the three live labels. Thus $F_6=hP_2$.
Two true early marks $Ah,A(ch)$ lie in $F_6$:
$A$ maps each rooted discrepancy to the next grade.
Also at every zero-height row the genuine scalar action on
$P_4$ is $Jp(x)=\int_0^x p(t)\,dt$, since
$Ac^j-c^{j+1}/(j+1)\in F_{j+2}$.
Independent physical feature rows allow at most two stages
at a single numerical clock, and exclude repeated identical
$(c,h)$ pairs. Quiet origins therefore cannot recur.

## No repeated live height label: the second apparent pseudo dies

In this case there are three live donor coordinates, one at
each of three distinct clocks $d_i$. The first proper row
with $h=0$ cannot precede any of these three live coordinates:
at most two preceding live donor taps would be killed by
the two marks $Ah=A(ch)=0$ and their distinct Vandermonde.
Only initial origin and self would remain, whose true
$C(2)$ requires the trapezoid and gives $h=x^3/6\ne0$.
This also covers a possible earlier live origin return; the
dead origin and the live origin are not pooled for the marks.

At every later $h=0$ row the same two marks set
\[
 \sum_{i=1}^3 A_{ki}h_i=\sum_{i=1}^3 A_{ki}h_i d_i=0
\]
on those actual three physical dirty coordinates.
Their raw taps therefore belong to the same one-dimensional
space, independently of the scalar outputs and the row
clock. Suppose the first two proper $h=0$ clocks were $u,v$.
They are distinct by feature independence and neither is
zero. For the polynomials
$f=t(t-u)(t-v)$ and $tf$ of degrees three and four,
every available zero-height donor vanishes at both rows
(including their respective selves). The two primitive
vectors $(Jf(u),J(tf)(u))$, $(Jf(v),J(tf)(v))$ would then
both be proportional to the same fixed vector obtained
from the three signed dirty taps. Their actual determinant is
$u^3v^3(u-v)^3/120\ne0$. No second such row exists.
This does **not** count the first zero-height row as pure
through grade seven: it may carry a true high-only defect.

## Some unequal-height dirty repeat: two donor pairs would be needed

If two live heights share a label then they differ, by feature
independence. The actual size-seven error built from two
size-three bush children puts $h^2$ in $F_7$, and $h^2$ is
not in $hP_2$ because division by each live height at that
label would give two different values for one polynomial.
Consequently $F_7=hP_2+\mathbb R h^2$. Now every zero-height
row really has no discrepancy through seven, giving the
complete original scalar $P_5$ action and all three true
marks $A(c^j h)=0$ for $j=0,1,2$.

At the first proper such row $q$, distinct numerical
Vandermonde forces each group's preceding dirty height
weighted tap to sum to zero in its own group. An incomplete
pair, with only one physical dirty donor so far, must have
zero tap, not merely zero pooled scalar correction. Only the
initial origin, self, and labels of completed dirty pairs can
therefore contribute to the scalar action.
If there is at most one such label $u$, the actual test
$t(q-t)(t-u)^2$ has zero discrete output but nonzero oriented
primitive. With no such label any $u$ works. Indeed its integral
is $q^3[10(u-q/2)^2+q^2/2]/60\ne0$. This uses no signs on the
individual taps. Both tests already fit $P_4$.

But two completed dirty pairs cannot occur before this first
proper pure row. Let $C$ be the squarefree hull of zero and
the three numerical dirty labels. It has degree at most
four and vanishes on all chronological donor coordinates
up to either physical row of any such pair. At each pair's
label the true scalar discrepancy $AC-JC$ is in $F_6=hP_2$.
Its two values there are equal to $-JC$ because both original
outputs are zero. Since their live heights differ, this
forces $JC$ to vanish at the label. Its derivative $C$
vanishes there too. The initial zero gives another double
root of $JC$. Neither completed dirty pair is at zero:
two such dirty coordinates plus the initial quiet one would
violate the two-dimensional physical fibre bound. Thus two
pairs would give at least six roots with multiplicity for
the nonzero polynomial $JC$ of degree at most five.
This contradicts the necessary donor count.

## Replay

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

No repository runtime prerequisites beyond Python and SymPy.
The finite arithmetic checks accompany the original-vector proofs above.
