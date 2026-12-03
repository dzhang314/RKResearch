# An exact 19-stage order-nine continuation of the centered-fifth head

The [signed retained-endpoint control](../erk12-f9-centered-fifth-retained-endpoint-eight)
can be continued to a different strict **19-stage real tableau
of exactly order nine** without changing its certified scalar mesh,
its genuine centered-fifth input or its four exact quadratic checks.
This is not a real order-twelve method or a new ERK12 bound.
The construction uses a true exact first adjoint and one linear
compatibility for a five-receiver tail, not a new nonlinear fit.

## 1. Fixed physical data and notation

All heads, scalar weights, clocks and the centered input are those
of the order-eight packet. In particular there are nine actual
old forward rows and ten actual raw appended rows, with one
retained **receiving** raw stage at primal \(X=1\). The two
physical ordinary weights there sum to that scalar site's weight.
The first raw eight clocks support the antisymmetric nonzero
column \(q\) of real centered fifth input; the last two have
\(q=0\). On the exact signed rule
\[
 \sum_i\lambda_i X_i^j q_i=0\quad(0\le j\le6),
 \qquad\sum_i\lambda_iq_i^2=\sum_i\lambda_iX_iq_i^2=0 .
\]
The old centered fifth combination \(\psi_F\) has zero
decoded polynomial and \(\chi\psi_F=1\). Its old incoming
vector is \(s_F=A_F\psi_F\), zero at the three physical
strong contacts. Use the actual matrix attachment
\((I_X-BE)D_9+q\chi\), with the new strict \(B\) below.
Let \(C\) denote multiplication by \(X\) on the raw rows,
and use \(J\) for actual continuous integration of a
polynomial from 0 to \(X\).

We prescribe the true first adjoint exactly on all raw
coordinates:
\[
                  W=\lambda^{\mathsf T}B
                          =\lambda^{\mathsf T}(1-C).      \tag{1}
\]
Its last entry is zero since the actual last clock is
1. This is an original literal weight column identity,
not an alignment used only after pooling. Define
\(W_2=W B,\ W_3=W_2 B,\ V_2=\lambda^{\mathsf T} C^2B\).
The remaining conditions to be paid are
\[
\begin{array}{rl}
 W_2 E f=\displaystyle\int J^2f & (f\in K_3\mathcal P_3),\\
 W_2q=W_2Cq=0,\\
 V_2 E h=\displaystyle\int X^2Jh,\quad V_2q=0 & (h\in H_6),\\
 W_3 E h=\displaystyle\int J^3h,\quad W_3q=0 & (h\in H_6),\\
 (\lambda\odot q)^{\mathsf T}B(q-E D_9s_F)=0 .&
\end{array}                                                    \tag{2}
\]
Here the two exact \(H_6\) source profiles are the actual
meanful and doubled-primitive directions of the F9 head.
The final line is an actual nested square read and
includes all the old physical entries in \(s_F\).

## 2. Exact solution of the physical five-receiver tail

Use zero rows of \(B\) at the first five raw sites.
On raw rows six through nine, write the \(4\times5\)
earlier fan as \(U\), and their internal strict block
as \(S\). The fifth late row (raw row ten) is determined
by (1) on its first nine columns once \(U,S\) are known.
Let indices on these four middle receivers be \(0,1,2,3\)
in their original order. Set the strict rows of \(S\)
to
\[
                     [],\quad[1],\quad[1,-1],\quad[1,-1,\kappa] .
\]
Define the **actual** four physical row weightings
\[
 a_i=\lambda_i(1-X_i),\quad c_i=\lambda_i(X_i^2-1),
           \quad d=aS,\quad e_i=\lambda_i q_i
\]
on those same four receivers. In the second and third
adjoints the final receiving row of \(B\) contributes
no new \(W\) or \(W_2\) coefficient: their entries there
are zero. The first adjoint correction by (1) means
\(V_2=W+cB_{\rm middle}\) on the entire raw row.
Thus the outputs on the first five true donors to
solve independently are \(aU,cU,dU,eU\).

Here is the single late compatibility rather than a
nonlinear fit. The six inputs of \(W_2\) in (2) are
the four evaluations \(E(K_3 X^j)\), \(j=0,\ldots,3\),
and \(q,Cq\). On the first five donors, five selected
input rows have nonzero determinant. Express the
remaining input row as a linear combination of those
five there. On the four middle receivers let \(L_*\)
be the **difference** between that remaining actual
input and the same combination; let \(b_*\) be the
corresponding difference of exact targets. Its only
remaining compatibility is
\[
                          (aS)L_*=b_* .
\]
The coefficient \(a_3(L_*)_2\) is live, with magnitude
above \(1/25000\). This determines \(\kappa\) exactly
and its enclosed value is in \((0.43,0.45)\).
Then solve the five remaining \(W_2\) equations
for \(aU\). On three selected actual early donor
columns solve \(cU\) and \(dU\) independently for
their two \(H_6\) and one centered input targets,
after subtracting the true \(cS,dS\) contributions.
On one live early donor solve \(eU\) for the last
line of (2), after subtracting \(eS\).
The \(4\times4\) matrix with rows \(a,c,d,e\)
is invertible, so these are literal independent
receiver choices and uniquely specify the chosen \(U\).
The row of \(B\) at the retained endpoint is completed
by (1); its tap on the penultimate \(1-\sigma\)
row is nonzero, separating it from the old horizon row.

All these solves are specified in \(\texttt{kernel9.py}\)
and their original pivots are verified outward, including
the actual rank of the four receiver combinations.
All raw taps are causal, all clocks have their prescribed
row sums, and all 19 physical strict rows are distinct.
The real root, all weight signs, and the square/mark zero
identities are unchanged from the pinned symmetric rule.

## 3. Why (1)–(2) pay the original order conditions

A word in \(B,C\) acts on a raw column from the left
by \(\lambda^{\mathsf T}\) and is read from the root
toward its bottom. Its continuous analogue replaces
\(B\) by \(J\) and \(C\) by multiplication by \(X\).
For words ending in \(B\), the sufficient original
old-source equations through length three are:
length one on \(K_3\mathcal P_4\); length two on
\(K_3\mathcal P_3\); length three on the two actual
\(H_6\) directions. These are 21 scalar equations.
In each case the target is the integral of the continuous
word on the same source. In addition all 11 words
of length at most three containing \(B\), applied to
\(q\), must be zero. Pure marked \(q\) moments are
already zero on the scalar mesh.

Equation (1) gives the length-one old reads by the
actual scalar rule and Fubini:
\(\sum\lambda_i(1-X_i)f(X_i)=\int J f\) for
\(f\in K_3\mathcal P_4\), since \(f\) vanishes at the
old contacts. The first line of (2) pays \(BB\).
The other length-two word is \(CB\), whose covector
is \(W-W_2\), matching
\(\int XJf=\int Jf-\int J^2 f\).
At length three the genuine \(BBB,CCB\) reads are
prescribed. For \(CBB\), use \((W-W_2)B=W_2-W_3\)
and \(\int XJ^2h=\int J^2h-\int J^3h\).
For \(BCB\), use
\[
                  W C B
                      =\lambda^{\mathsf T}(C-C^2)B
                      =(W-W_2)-V_2 ;
\]
the target is \(\int J(XJh)=\int (X-X^2)Jh\).
These are exact continuous identities. The same row
identities imply the \(q\) zero reads from (2) and
the pure marked \(W\) moments. For example words
ending with one or two \(C\)'s use \(WCq,WC^2q\)
or \(W_2Cq\). No \(q\) relation is imposed using
a nominal profile. Substitution replays all 34
word and square conditions independently.

To see the connection to every original tree, write
\(g_t\) for the nominal derivative, \(h_t=g_t-D_9
\Phi_{t,F}\) for the actual head source, and \(e_t\)
for the actual raw derivative error. Through size
nine there is at most one child \(u\) of size at least
five. When it occurs, the other-child genuine
primitives have their nominal product \(p\), so
the true source column \(z_t=E h_t+e_t\) satisfies
\[
 z_t=E(h_t-pJh_u)+C_p B z_u
                         + C_p q\chi(\Phi_{u,F}).
\]
At each old contact the first bracket vanishes
because the incoming integration and evaluation
are literal; the bracket has degree at most
\(|t|-1\). If there is no such child, \(e_t=0\)
and \(z_t=E h_t\) with the same contact zeros.
Expanding in the unique large-child path, the
subtree old-source coefficient is thus one of
the listed spaces at the corresponding word grade:
at grade three its size is at most six, and any
nonzero bracket is the actual size-six source,
since a size-five child's \(h\) is zero.
The \(q\) insertions all have word cost at most
three because their child has size at least five.
At the root the old contact errors and the raw
\(-pJh_u\) error combine into \(-\int pJh_u\)
by the exact scalar rule. After using the word
payments, the continuous part of the telescoping
recurrence is exactly \(h_t-pJh_u+pJh_u=h_t\);
the root error therefore cancels. This proves all
ordinary orders through nine with exact identities.
The finite enclosures below are independent checks
on the actual literal method.

## 4. Squares and strict order-ten separation

As in the pinned order-eight packet, the actual vector
\(A\psi\) has old part \(s_F\), raw part \(q\), and
zero on the old contact rows. The actual square and
first mark are zero by the signed pair rule.
For its unary parent, the old square polynomial
\(D_9(s_F^2)\) vanishes at the three contacts, by their
literal evaluations. Its integral is therefore paid
by (1), and \(Wq^2=0\) follows from the marked square
rule. This gives the actual unary square payment,
without requiring that the original stage squares
themselves vanish. For the nested \([[\psi],\psi]\)
the last line of (2) pays the true trailing read;
the remaining polynomial term is killed by the
marked \(q\) moments, and the direct centered term
by the square rule. Unlike the earlier two-receiver
control, some receiving rows here have \(q\ne0\);
the nested square is earned by the explicit
actual equation, not vacuous lack of transmissions.

Both original root-multiset and normalized leaf-graft
recursions enclose all **486** ordinary through-nine
equalities and the four physical centered square
outputs. The literal size-ten tree with three leaf
children and the size-six bush as fourth child has
ordinary elementary-weight defect in
\((-0.0000013895,-0.0000013893)\).
Thus the order is exactly nine.

## Replay

With Python 3 and python-flint run:

    sha256sum -c MANIFEST.sha256
    python3 -B bound9.py | cmp - bound9.log
    python3 -B trees9.py | cmp - trees9.log

Use RK_RESEARCH_DIR for the canonical research directory
if replaying elsewhere. The earlier exact head, radius
and original signed square data are pinned by manifest.
No Lean verification or order-twelve stage-bound claim
is made.
