# A resonant transmitting mirror with a strict real 19-stage order-eleven method

This is a **19-stage real explicit tableau of exactly order eleven**.
It uses the terminal-1 transmitting mechanism of the
[order-ten control](../erk12-f9-transmitting-terminal-one-ten),
with a different exact scalar mesh and two paid higher covector
relations. Blocking the actual signed transfer first changes
an elementary weight at size eleven. This does not improve the
general ERK11 or ERK12 bound, and the
[separate order-twelve veto](../erk12-f9-transmitting-mirror-terminal-one-veto)
applies to its physical chart.

## 1. Literal layout, scalar rule and causal tail

Use the nine original old rows and degree-four dense-five decoder
from the [paid rough mirror](../erk12-f9-paid-rough-mirror-nine).
The physical chronology is nine old rows, eight distinct
off-contact clean rows, the old third-row mirror with clock \(r\)
and mass \(-1\), then the retained clean row \(w\) of clock 1.
The mirrored original rough row has ordinary weight \(+1\).
Write \(X\) for the nine clean clocks, \(T=1-X\),
\(t=1-r\), and \(\lambda\) for their actual masses.
The first seven clean clocks are the exact rational decimals
in \(\texttt{root.json}\), and the penultimate clock \(X_v\)
is the exact solution of the one degree-eleven nodal moment.
All eleven effective scalar masses come from true cardinal
integration, retaining \(\lambda_w=1/8\) from the scalar site
at 1 and leaving the remainder on the original old horizon.
They give exact scalar degree eleven. No weights of opposite
sign are discarded.

The final clean row uses the added compensated tap
\(s(\Phi_{\rm mirror}-\Phi_{F,r})\) with \(\lambda_w s=-t\).
The mirror itself reads the old row plus \(\nu E D_9\)
and the actual clean taps \(-\nu\), with \(\nu_w=0\).
All other clean attachments are \((I_X-BE)D_9\) with
strict clean block \(B\). Put
\(Q_j=\lambda^{\mathsf T}T^jB\),
\(M_j=Q_j+t^j\nu\), and \(N=\nu B\).
As in the order-ten control impose
\[
                   M_0=\lambda^{\mathsf T}T,\qquad
                   M_1=\lambda^{\mathsf T}T^2/2.
\]
Let \(a=T_v\), \(b_0=2ta/3\), and further impose
\[
                      Q_2=\lambda^{\mathsf T}T^3/3-b_0\nu .
                                                               \tag{1}
\]
Substituting \(\nu=\lambda^{\mathsf T}T-\lambda^{\mathsf T}B\)
gives two linear equations per donor column, with rows
\(\lambda^{\mathsf T}(T-t)\) and
\(\lambda^{\mathsf T}(T^2-b_0)\) acting on \(B\).
The seven early columns solve for their original taps
into \(v,w\) by a determinant \(\lambda_v\lambda_wta^2/3\)
of magnitude above \(0.000014\). At column \(v\) only
\(w\) is available; the two equations agree exactly
because \(b_0=2ta/3\). The last column is identically
zero. Thus all three covectors hold exactly with only
the 21 earlier strict coefficients of \(B\) free.

## 2. A regular 22-dimensional real fibre and exact identities

A third higher exact covector identity is
\[
             Q_3=\lambda^{\mathsf T}T^4/4
                            +(\alpha+\beta T)\nu+\gamma N,
             \qquad \alpha=-ta^2/2-\beta a .
                                                               \tag{2}
\]
In this row formula \((\alpha+\beta T)\nu\) denotes
entrywise multiplication by the indicated scalar
polynomial. The last coordinate is zero on both
sides. At \(v\), \(Q_3,N\) are zero by strictness
and the final unit clock, while
\(\nu_v=\lambda_v a^2/(2t)\) by \(M_1\); this is exactly
why the displayed \(\alpha\) pays that coordinate.
Only seven earlier equations remain for (2).

With \(I_k(f)=\int_0^1 J^k f\,dX\), impose the remaining
15 equations
\[
 \begin{array}{rl}
        \nu E f=0 & (f\in K_3\mathcal P_4),\\
        N E f=0 & (f\in K_3\mathcal P_3),\\
        Q_4 E h=24 I_5(h),\quad
        N B E h=0,\quad \nu TB E h=0 & (h\in H_6).
 \end{array}                                                    \tag{3}
\]
Here \(H_6\) consists of the two actual size-six old
source directions, not a nominal choice.
The 21 earlier taps and two coefficients \(\beta,\gamma\)
give 23 coordinates, with one exact rational tap anchored.
The 22 remaining coordinates are defined by (2)–(3)
in the rational-centred infinity-radius \(10^{-62}\) box.
The exact-rational preconditioned outward verification
bounds the centre correction by \(10^{-100}\) and
the operator infinity norm of the derivative by
\(10^{-48}\) throughout. A contraction in that closed
box gives a common exact real zero; earlier causal
denominators, the exact sextic real branch, and the
actual physical scalar guards are separately checked.

To see why these equations suffice, the original
two-edge covector with marks \(T^j\) outside and \(T^k\)
inside is \(M_j T^kB-\lambda_w s\,T_w^j t^k\nu\).
For \(j=0\) this equals \(M_{k+1}\); the continuous
target is likewise \(\int J(T^kJf)=\int T^{k+1}Jf\).
For \(j>0\) the correction is zero because \(T_w=0\).
This is a real physical transmission identity, not
an imposed nominal equivalence of two different roots.

After this reduction the one- and two-cost rows
\(M_0,M_1\) are canonical and paid. For cost three,
\(M_2\) and \(M_1B\) read \(2I_3,I_3\) on
\(K_3\mathcal P_4\), by (1) and \(\nu E f=0\).
For cost four the four rows
\(M_3,M_2B,M_1TB,M_1B^2\) read
\(6I_4,2I_4,3I_4,I_4\) on \(K_3\mathcal P_3\).
In fact (2) gives the canonical \(Q_3\) on this
space since both \(\nu\) and its one mark, and \(N\),
annihilate it; then \(Q_2B=Q_3/3-b_0N\).

At cost five the reduced rows on \(H_6\) are
\[
 \begin{array}{c|rrrrrrrr}
 \text{row}&M_4&M_3B&M_2TB&M_2B^2
           &M_1T^2B&M_1TB^2&M_1BTB&M_1B^3\\
 \text{target divided by }I_5&24&6&8&2&12&3&4&1 .
 \end{array}
\]
Indeed (2) gives \(Q_3B=Q_4/4+\alpha N+\beta\nu TB+\gamma NB\);
(1) gives \(Q_2TB=Q_4/3-b_0\nu TB\) and
\(Q_2B^2=Q_3B/3-b_0 NB\).
All their extra terms vanish on \(H_6\) by (3).
The continuous factors follow by Fubini from
\(\int T^jJf=j!I_{j+1}(f)\).
The \(T\)-word assertions imply the primal \(X\)-word
ones because the smaller-cost source spaces contain the
larger-cost ones.

## 3. The true rough shapes and all original trees

For actual clean source \(z_u=E h_u+e_u\), the mirror
primitive difference is \(-\nu z_u\).
The protective equations (3) imply \(\nu z_u=0\) through
size eight. For a no-large-child source its old bracket
is in \(K_3\mathcal P_4\). The size-seven continuing
term uses \(BEH_6\); at size eight the other possible
terms are \(BE(K_3\mathcal P_3)\), \(B^2EH_6\), and
\(CBEH_6\), all killed by (3) with \(C=1-T\).
At these sizes no unmodeled clean transfer term
survives: the affected mirror child is even smaller
and its primitive difference is already zero. This
also proves mirror equality with the old row through
size nine.

Up to order eleven an original tree can have at most
one child of size at least six at any vertex. An actual
rough sibling factor first differs from nominal at
size three, at which point its large-child input has
size at most seven (and at most eight even at order
twelve). The protective condition makes such terms
zero, also in the transmitting path. The remaining
physical leaf marks are precisely the words above.
A bottom bracket of size \(m\) has degree at most
\(m-1\) and is zero at all three actual old contacts.
At word cost \(d\le4\) it therefore belongs to
\(K_3\mathcal P_{7-d}\); at cost five it is in \(H_6\).
The continuous bracket expansion telescopes along
the unique large-child path after replacing each
paid word by its continuous target. It cancels the
actual scalar-integrated primitive error. Trees without
a large child are already paid by the exact scalar rule.
This proves every original order condition through eleven.

## 4. Independent validation and a strict failure

The physical replay encloses all 103 original primal
word equations and 13 rough protection equations.
The original root-multiset and normalized leaf-graft
recursions each enclose all **3,047** elementary weights
through eleven, verify the first nonzero mirror
difference at size ten, and the first effect of the
physical outgoing signed tap at size eleven.
For the double-unary parent of the size-nine bush,
blocking that tap changes the original size-eleven
output (active minus blocked) by
\((2.14346590,2.14346593)\cdot10^{-6}\).
The size-twelve tree with five leaves and one
size-six bush has ordinary elementary-weight defect
in \((6.11680841,6.11680844)\cdot10^{-7}\).
Both original recursions separate 3,906 size-twelve
failures. The exact order is therefore eleven.

With Python 3 and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B bound.py | cmp - bound.log
    python3 -B literal.py | cmp - literal.log
    python3 -B trees11.py | cmp - trees11.log

Use RK_RESEARCH_DIR for the canonical research directory
when needed. The exact root and mathematical word
sufficiency prove all equalities; the separate finite
recursions are interval validations and certify strict
failure. No Lean verification is claimed.
