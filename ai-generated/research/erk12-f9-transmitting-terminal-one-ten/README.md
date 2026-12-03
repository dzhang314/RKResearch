# A resonant transmitting mirror with a real 19-stage tableau of order ten

A retained clean row at clock \(1\) and a live compensated input
from a preceding rough mirror give a strict **19-stage real tableau
of exactly order ten**. Blocking the physical tap first changes an
original output at size ten. The raw clean block has maximum
entry magnitude less than \(3.3\). This is outside the
[off-contact terminal obstruction](../erk12-f9-transmitting-mirror-offcontact-terminal-veto);
it is not a new ERK11 or ERK12 bound.

## Physical coefficients and the exact resonance

Use the nine physical old rows and exact dense-five decoder
from the [paid rough mirror](../erk12-f9-paid-rough-mirror-nine).
Choose seven clean clocks as in \(\texttt{model.py}\).
The next clean clock makes
\(\int_0^1 K_3 P_7(X)(X-X_8)\,dX=0\), with
\(K_3=X(X-1)(X-\sigma)\) and \(P_7\) the seven-clock
nodal polynomial. Its divided moment is nonzero. There are
11 effective scalar clocks (three old contacts plus eight
off-contact clean clocks), with actual cardinal weights
exact through degree eleven by the additional nodal moment.
The final clean row \(w\) is placed at clock \(1\), shares
the scalar mass there with the old horizon row, and has
weight \(\lambda_w=1/8\). It is retained, not fused.

The chronological order is nine old rows, eight clean rows,
the rough mirror at the third old clock \(r\), and the final
clean row \(w\). The old rough row and mirror have weights
\(+1,-1\), respectively. The mirror uses the actual old
incoming row plus \(\nu E D_9\), and its actual clean taps
are \(-\nu\) with \(\nu_w=0\). The last clean row uses
the added compensated term \(s(\Phi_{\rm mirror}-\Phi_{F,r})\),
with \(\lambda_w s=-(1-r)\). The other clean rows use the
actual attachment \((I_X-BE)D_9\) and the strict clean
block \(B\) as before. The original clock row sums are exact.

Write \(T=1-X\), \(t=1-r\), and
\[
             M_j=\lambda^{\mathsf T}T^jB+t^j\nu .
\]
Impose the two full physical covectors
\[
                 M_0=\lambda^{\mathsf T}T,\qquad
                 M_1=\lambda^{\mathsf T}T^2/2 .           \tag{1}
\]
The first defines \(\nu=\lambda^{\mathsf T}T-\lambda^{\mathsf T}B\)
and gives \(\nu_w=0\) by strictness and \(X_w=1\).
The second is the per-column linear equality
\(\lambda^{\mathsf T}(T-t)B=\lambda^{\mathsf T}T(T/2-t)\).
It solves for all eight actual final-clean-row taps from
the earlier 28 taps with live denominator \(-\lambda_w t\).
The last column is zero identically.

A word with an outer mark \(T^j\), first primitive, then
an inner mark \(T^k\) and second primitive uses the true
two-edge covector
\[
               M_j T^kB-\lambda_w s\,T_w^j t^k\nu .
\]
This is the actual transmitting correction: the first
edge enters the final clean row and the second flows via
its actual mirror rather than through clean \(B\).
No row reads the last clean coordinate.
At \(j=0\) its value is **exactly** \(M_{k+1}\) by (1)
and \(\lambda_w s=-t\). The continuous equality is the
true Fubini relation
\(\int J(T^k J f)=\int T^{k+1}J f\).
At \(j>0\) the transmitting correction is zero since
\(T_w=0\). Thus all initial unmarked two-edge words
reduce exactly to positive outer marks; this is the
specific reason for choosing the terminal clock and
physical signed tap together.

## A 14-equation sufficient real fibre

Put \(Q_j=\lambda^{\mathsf T}T^j B\) and
\(I_k(f)=\int_0^1 J^k f\,dX\).
The remaining exact equations are
\[
 \begin{array}{rl}
 Q_2 E f=2 I_3(f),\quad \nu E f=0
              & (f\in K_3\mathcal P_3),\\
 Q_3 E h=6 I_4(h),\quad Q_2 B E h=2 I_4(h),\quad \nu B E h=0
              & (h\in H_6).
 \end{array}                                                     \tag{2}
\]
There are 14 equations on the 28 earlier strict taps.
The exact rational anchors in \(\texttt{root.json}\) fix
14 of them. The remaining 14 are defined as the unique
real root in the radius \(10^{-62}\) box.
The outward certificate refines the old sextic root,
checks the causal denominator, and uses an exact rational
inverse of the centre Jacobian approximation. The
preconditioned map has centre correction below
\(10^{-100}\) and derivative infinity norm below
\(10^{-48}\) on the box. Therefore all 14 equations have
a common exact real root there.

The usual one-large-child expansion through order ten
needs a word of cost \(d\) ending in \(B\) on
\(K_3\mathcal P_{6-d}\) for \(d\le3\), or \(H_6\) at
\(d=4\). At cost one (1) pays the old sources by the
exact scalar quadrature. At cost two the reduced \(M_1\)
pays \(I_2\). At cost three only \(M_2=Q_2+t^2\nu\)
and \(M_1B=Q_2/2\) remain, with targets \(2I_3,I_3\).
At cost four the four reduced rows and targets are
\[
  M_3:6I_4,\quad M_2B:2I_4,\quad M_1 TB:3I_4,
                  \quad M_1 B^2:I_4 .
\]
Here \(M_3=Q_3+t^3\nu\), \(M_2B=Q_2B+t^2\nu B\),
and the last two are \(Q_3/2,Q_2 B/2\).
Thus (2) pays all of them. Returning to the primal \(X\)
marks is justified by linearity and the nested source
spaces for shorter words.

The old mirror is rough at higher sibling shapes.
There is no replacement of such a true nonzero factor
by its nominal model: (2) gives \(\nu z_u=0\) through
size seven for the relevant actual clean sources.
Through size six it follows from \(\nu EH_6=0\); at
size seven the old contact-zero bracket is in
\(K_3\mathcal P_3\), and the only continuation is
\(BEH_6\). Both are killed in (2).
This also proves that the actual mirror agrees with
the original row through size eight. In an ordinary
tree through ten, a rough sibling factor requires at
least three other vertices at the direct mirror
or at the transmitting inner mirror. Its affected
child then has size at most six, so that term is zero.
These are genuine original rooted facts.

Finally, after the marked word operations the continuous
bracket recursion telescopes. For a large child \(u\),
the actual old contact and clean baseline error
\(-pJh_u\) is paid by exact scalar quadrature, and the
remaining expanded words pay \(\int pJh_u\).
If there is no large child, scalar quadrature is
already sufficient. This proves all true ordinary
conditions through order ten, not equality inferred
from small enclosures.

## Physical checks and the next failure

Both independent literal root-multiset and leaf-graft
recursions enclose all **1,205** original weights through
ten. The actual mirror first differs at size nine.
In the size-ten double-unary parent of the size-eight
bush, blocking the compensated tap changes the original
output (active minus blocked) by
\((-1.52621209,-1.52621207)\cdot10^{-6}\).
The size-eleven tree with four leaves and one size-six
bush has ordinary elementary-weight defect in
\((9.47240237,9.47240239)\cdot10^{-7}\).
Both recursions separate 1,299 size-eleven failures.
The exact order is therefore ten.

With Python 3 and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B bound.py | cmp - bound.log
    python3 -B literal.py | cmp - literal.log
    python3 -B trees10.py | cmp - trees10.log

Use RK_RESEARCH_DIR for the canonical research directory
when needed. No Lean verification is claimed.
