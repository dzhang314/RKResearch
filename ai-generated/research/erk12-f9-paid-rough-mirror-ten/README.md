# A real 19-stage rough-mirror method of exactly order ten

This continues the
[exact order-nine paid rough mirror](../erk12-f9-paid-rough-mirror-nine)
on the same actual nine old and nine clean clocks. A new real clean
block and mirrored row give a strict **19-stage tableau of exactly
order ten**. The two equal-clock rough rows now have equal original
profiles through size nine and first differ at size ten. This is
not an order-eleven or order-twelve method.

## 1. Physical data and the two exact row relations

The old rows, \(D_9\), \(K_3=X(X-1)(X-\sigma)\), and the two
actual \(H_6\) directions are the pinned data. The old third
row at \(r\) has mass \(+1\). The last, physically retained row
at the same clock has mass \(-1\), old attachment
\((A_F)_r+\nu E D_9\), and actual raw taps \(-\nu\).
The nine clean rows have strict block \(B\), weights \(\lambda\),
and old attachment \((I_X-BE)D_9\). Their scalar rule, including
the other three old contact masses, is unchanged and is exact
through degree eleven.

Write \(T\) for multiplication by \(1-X\) on these nine clean
slots and \(a=1-X_9=1/12\) for the last *clean* clock deficit
(one-based raw numbering). Define
\[
 \begin{split}
 W&=\lambda^{\mathsf T}B+\nu,\qquad U=\lambda^{\mathsf T}TB,\\
 Q&=\lambda^{\mathsf T}T^2B,\qquad N=\nu B .
 \end{split}
\]
We impose the full physical relations
\[
        W=\lambda^{\mathsf T}T,\qquad
        2U=\lambda^{\mathsf T}T^2-a\nu.                  \tag{1}
\]
Choose the 28 strict entries in the first eight clean rows.
Substituting \(\nu=\lambda^{\mathsf T}T-\lambda^{\mathsf T}B\)
into the second relation gives
\[
   \lambda^{\mathsf T}(T-a/2)B
                      =\lambda^{\mathsf T}T(T-a)/2 .
\]
The last column is identically zero. Each preceding column
solves separately for its actual tap in the ninth clean
receiver, with coefficient \(\lambda_9 a/2\ne0\).
This is precisely the causal formula in \(\texttt{model.py}\).
It creates no entries above or on the diagonal. Both equalities
in (1) hold by construction.

For a polynomial \(f\), let \(I_k(f)=\int_0^1 J^k f\,dX\).
The remaining 21 scalar equations defining the real fibre are
\[
 \begin{array}{ll}
    \nu E f=0 & (f\in K_3\mathcal P_4),\\
    Q E f=2 I_3(f),\quad N E f=0 & (f\in K_3\mathcal P_3),\\
    Q B E h=2 I_4(h),\quad \lambda^{\mathsf T}T^3B E h=6 I_4(h),
       \quad N B E h=0,\quad \nu TB E h=0 &(h\in H_6).
 \end{array}                                                    \tag{2}
\]
The attached \(\texttt{root.json}\) fixes seven of the 28 taps
to its exact rational decimals; the other 21 coordinates are
the unique zero of (2) in their specified real box.
\(\texttt{bound.py}\) refines the exact head sextic branch,
checks the causal denominator, and uses the rational inverse
of the centre Jacobian approximation as a fixed preconditioner.
The preconditioned Newton map has centre correction below
\(10^{-100}\), norm of derivative below \(10^{-48}\) throughout
the closed infinity-radius \(10^{-62}\) box, and maps that
box strictly into itself. The contraction theorem gives an
exact real zero of all 21 equations. No rounded coefficients
define the tableau.

## 2. Exact sufficiency of the reduced system

For an output mark \(T^j\), the actual first covector is
\(M_j=\lambda^{\mathsf T}T^jB+(1-r)^j\nu\).
Interior \(B\)'s act only on the clean rows.
The continuous reading of a word replaces a \(B\) by \(J\)
and \(T\) by multiplication by \(1-X\), including the
continuous leading \(T^jJ\) for \(M_j\).
For reference, \(\int T^j Jf=j!I_{j+1}(f)\).

There are 48 old-source equations through cost four:
a word of cost \(d\) ending at its bottom in \(B\) reads
\(K_3\mathcal P_{6-d}\) for \(d\le3\) and the actual
\(H_6\) for \(d=4\). Its target is the integral of the
continuous word. At cost one, \(M_0=W\) pays by exact
scalar quadrature, since the source vanishes at all
three old contacts. At cost two, \(M_0B=U\) and
\(M_1=U+(1-r)\nu\) both read \(I_2\) by (1)–(2).

At cost three, the exact row identities
\[
 \begin{array}{ll}
 M_0B^2=(Q-aN)/2,& M_1B=(Q-aN)/2+(1-r)N,\\
 M_0TB=Q,&M_2=Q+(1-r)^2\nu
 \end{array}
\]
give the targets \(I_3,I_3,2I_3,2I_3\).
At cost four the eight rows and their true targets on \(H_6\)
are
\[
 \begin{array}{c|cccccccc}
 \text{row}&M_0B^3&M_0BTB&M_0TB^2&M_0T^2B
              &M_1B^2&M_1TB&M_2B&M_3\\
 \text{target}/I_4&1&3&2&6&1&3&2&6 .
 \end{array}
\]
For these, use \(M_0B^3=(QB-aNB)/2\),
\(M_0BTB=(\lambda^{\mathsf T}T^3B-a\nu TB)/2\),
\(M_0TB^2=QB\), \(M_0T^2B=\lambda^{\mathsf T}T^3B\)
and the expressions for \(M_1,M_2,M_3\).
Every additional \(N,NB,\nu TB,\nu\) term appearing here
is killed by (2) on the indicated inputs. The target
coefficients follow from Fubini; for example
\(\int J^2(TJh)=\int T^3Jh/2=3I_4(h)\).
Changing back from \(T\) to \(X=1-T\) is valid by linearity:
the spaces tested for larger word costs are contained in the
lower-cost spaces. These are exact consequences of (1)–(2).

## 3. True centered mirror protection and every ordinary tree

For a tree \(u\), write \(h_u=g_u-D_9\Phi_{u,F}\) and
\(z_u=Eh_u+e_u\), where \(e_u\) is its error on the clean
raw rows. For a unique child \(v\) of size at least six and
the nominal product \(p\) of the other children's primitives,
\[
             z_u=E(h_u-pJh_v)+C_p B z_v .
\]
At the bottom there is no raw profile error; the applicable
old bracket vanishes at the three literal contacts and
has degree at most \(|u|-1\). At size six it is in
the actual \(H_6\). All these facts use the original incoming
integration and evaluation, not a scalar replacement of a
rough old row.

In fact (2) implies \(\nu z_u=0\) for every \(|u|\le8\).
Through size six the source is \(Eh_u\) and lies in \(EH_6\)
or is zero. At size seven the bracket is in \(K_3\mathcal P_3\)
and the only continuing term is \(BEH_6\). At size eight
the first bracket is in \(K_3\mathcal P_4\); the only other
possibilities are \(B E(K_3\mathcal P_3),B^2EH_6\), and
\(CBEH_6\). The last one is also killed since \(C=1-T\).
Thus the retained mirror agrees with the old row through
size nine. This is an actual rooted equality, not an
interval-based inference.

For the original output tree, there is at most one child
of size six or more. Its exact mirror primitive difference
is \(-\nu z_u\), while its sibling primitive factors
are evaluated on the true old row at \(r\). If siblings
have total size at most two those factors are nominal.
When their size is three and order is at most ten, the
large child has size six, so \(\nu z_u=0\); no rough
shape has been replaced for a nonzero contribution.
The protection through size eight actually removes these
rough-shape discrepancies through order twelve regardless
of whether the remaining high word conditions hold.

The old contact and clean raw parts of the primitive
\(-pJh_u\) are paid by the exact pooled scalar rule.
The remaining clean source expansion along the unique
large-child path has word cost \(d\le4\). At a source of
size \(m\le10-d\) its contact-vanishing bracket belongs
to \(K_3\mathcal P_{6-d}\); at cost four it is a
size-six source in \(H_6\). Using the exact word
payments above replaces the discrete path expansion
by its continuous version, which telescopes to \(h_u\).
It therefore cancels the primitive error exactly.
When there is no large child, scalar quadrature suffices.
This proves all ordinary tree equations through size ten.

## 4. Physical replay and strict order-eleven failure

The two independent literal root-multiset and leaf-graft
recursions enclose all **1,205** original ordinary weights
through size ten. The original size-ten unary parent of
the size-nine bush distinguishes the mirror from the old
rough row: the ordinary stage-profile difference is in
\((0.00029108231516,0.00029108231517)\).
The original size-eleven tree with four leaves and one
size-six bush has its elementary-weight defect strictly
in \((-6.85428624,-6.85428621)\cdot10^{-7}\).
Both recursions separate 1,465 failures at size eleven.
Hence the order is exactly ten. Here the physical tableau
can be ill-scaled (the largest raw tap is near 27,004);
the exact order assertion does not rely on that producing
a small finite residual.

With Python 3 and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B bound.py | cmp - bound.log
    python3 -B literal.py | cmp - literal.log
    python3 -B trees10.py | cmp - trees10.log

Set RK_RESEARCH_DIR to the canonical research directory
when needed. The mathematical sufficiency above proves
equalities independently of the finite validation. The
certified failure and true mirror separation use outward
intervals. No Lean verification is claimed.
