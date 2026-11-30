# Real width-20 earlier-feature escape, with exact order nine and a later rank limit

Retain the literal first eight forward rows and three old weighted
copy clocks from the
[certified width-21 order-fourteen method](../dirk14-twenty-one-restored/README.md).
Change the twelve late scalar clocks and their signed weights. A
single added forward response, the coefficient of degree four in
the old decoder, now earns a **nonzero actual size-six defect**.
The construction below gives:

- A real distinct fifteen-site scalar rule of degree thirteen.
  Its nonzero height vector satisfies every required degree-eight
  linear and degree-three quadratic scalar moment.
- A literal causal 20-stage real tableau of **exact ordinary order
  nine**. It also satisfies every rooted condition through fourteen
  whose root children have size at most six. These are separate
  properties, not an ordinary order-fourteen claim.
- A general limitation of this response: with this same old bank
  and twelve distinct live late clocks disjoint from the old
  copies, order fourteen must change at least one genuine
  **size-five** late stage profile. Releasing the degree-four
  coefficient changes size-six profiles first and is too late
  for this objective, regardless of the interpolation degree.
  A separate direct rank argument closes degrees ten and eleven;
  the degree-twelve hull calculation is only a rank screen.

No real DIRK14 bound changes.

## 1. The earlier defect really needs interpolation degree at least ten

Write \(X=1-c\), \(P_d=\mathbb R[X]_{\le d}\), and \(B\) for the
monic cubic of the three old reflected copy clocks, one of which
is \(1\). Let \(L\) be a monic hull on twelve distinct live late
sites disjoint from the old copies. Let \(\Xi\) interpolate an
actual nonzero primitive discrepancy of a size-five child on
all fifteen active sites, where the old three values are zero.
Real order fourteen would require
\[
     \sum b_i\Xi(X_i)P_8(X_i)=0,\qquad
     \sum b_i\Xi(X_i)^2P_3(X_i)=0.                            \tag{1}
\]
These are the actual one-child and two-child comparisons with
clock leaves. The two primitive inputs are adjusted by the
scalar child primitive; the scalar terms cancel by quadrature
and the cross term by the first comparison.

Cardinal leading coefficients and independent Vandermonde rows
give on the late sites
\[
              b_i\Xi(X_i)=\frac{p(X_i)}{L'(X_i)},\quad p\in P_2,
              \qquad
              \operatorname{rem}_L(p\Xi)\in P_7 .             \tag{2}
\]
The polynomial \(p\) is nonzero because the discrepancy is live
at some late site. If \(\deg\Xi\le9\), then
\(\deg(p\Xi)\le11\), and (2) gives \(\deg\Xi\le7\). Degrees
at most six contradict
\(\int_0^1\Xi^2=\sum b_i\Xi(X_i)^2=0\), using scalar
quadrature and the first comparison with the polynomial \(\Xi\).
For degree seven, \(\Xi(1)=0\) and
\(\int\Xi\,(\Xi/(X-1))=\int(X-1)(\Xi/(X-1))^2<0\);
the left side would be zero by the first comparison and degree
thirteen. This proves the minimum degree without assuming any
sign for the weights.

## 2. Exact scalar construction at that minimum

Keep the old \(B\) (its roots are \(1,.779496\ldots,.930942\ldots\)).
Use the polynomial integral \(I(f)=\int_0^1 f(X)\,dX\).
Let \(R_4\) be the unique monic degree-four polynomial with
\(I(B^2R_4 P_3)=0\). Let \(S_3\in P_3\) be the unique solution of
\(I(B(1+B S_3)P_3)=0\). The same positive \(B^2\) Gram serves
both solves. Fix the rational constants
\[
 \epsilon=q_0=10^{-6},\qquad \eta=10^{-20},\qquad
 Q_2=(X+1/3)(X-4/3).
\]
Set
\[
 R=B R_4+\epsilon(1+B S_3),\quad
 \Xi=B R,\quad Q=q_0+B Q_2 .
\]
Then \(\deg R=7,\deg\Xi=10,\deg Q=5\), all monic,
and \(I(\Xi P_3)=0\).
Let \(\lambda(f)=[X^9]\operatorname{rem}_{\Xi} f\).
Solve \(T\in P_6\) from the seven exact linear equations
\[
       I\big(B\operatorname{rem}_{R}(T v)\big)
                              =-\lambda(Q v)\quad(v\in P_6).
\]
The outward determinant is strictly positive. Put
\[
                 L=R Q+\eta T,\qquad \Omega=B L .
\]
Each of the seven \(R\) roots and twelve \(L\) roots is attained
in its own rational sign bracket. The respective degrees prove
there are no other roots. The replay guards their pairwise
separation, and separation from the three old sites and both
roots of \(Q_2\).

The linear functional
\[
 \Lambda(f)=I(\operatorname{rem}_{\Xi} f)
                          +\eta\lambda(f\mathbin{\operatorname{div}}\Xi)
 \qquad(f\in P_{23})
\]
agrees with \(I\) on \(P_{13}\) by \(I(\Xi P_3)=0\). It kills
\(\Xi P_8\) and \(\Xi^2 P_3\), and \(\Lambda(\Xi X^9)=\eta\).
It also kills \(\Omega P_8\). Indeed for every \(u\in P_8\),
polynomial division gives
\[
       \Lambda(\Omega u)
       =\eta\{I(B\operatorname{rem}_{R}(T u))+\lambda(Q u)\},
\]
because the quotient from \(T u/R\) has degree at most seven.
For \(u\in P_6\) the braces vanish by the solve. For
\(u=R a,\ a\in P_1\), the first term is zero and the second
equals \([X^2]\operatorname{rem}_{B}(Q a)=0\), since
\(Q\bmod B=q_0\). These two kinds span \(P_8\).

Use the fifteen cardinal weights for \(\Lambda\) on the roots
of \(\Omega\). They implement \(\Lambda\) through degree
twenty-three, because the divided part of any such polynomial is
in \(\Omega P_8\). This proves (1) and ordinary scalar exactness
through thirteen. At a late root the exact weight is
\[
                  b_i=\frac{\eta Q_2(X_i)}
                             {\Xi(X_i)L'(X_i)} .             \tag{3}
\]
To see this, apply (2) to the represented moments, without first
assuming the weights are live. The ninth moment makes \([X^2]p=\eta\).
Since \(p\Xi-\eta L\in P_7\) and
\(Q_2\Xi-L=-q_0R-\eta T\in P_7\), it follows that \(p=\eta Q_2\).
Thus (3) has live numerator and denominator. At each old
copy \(x\) use \(I(\operatorname{rem}_{\Xi}(\Omega/(X-x)))/\Omega'(x)\);
the \(\eta\)-part of its cardinal is zero by degree. These three
weights are also signed and live, certified independently.
All five other old weights stay zero.

## 3. Literal causal Newton solve after releasing one old coefficient

Let \(D\) be the actual old degree-five forward-clock decoder
and \(\mathcal E\) its evaluation on the twelve new clocks.
Let \(Z(v)=v_{\rm late}-\mathcal E D(v_{\rm old})\), and set
\(F=B^2,\ \sigma=-F'(X)\), the latter equal to the forward
derivative of \(F\). Keep the literal old rows and define
\[
 (Av)_{\rm late}=\mathcal E J_cD(v_{\rm old})+NZ(v)
                                   +\Xi\,[c^4]D(v_{\rm old}),
 \qquad J_c f=\int_0^c f(t)\,dt .                              \tag{4}
\]
All polynomial vectors here are evaluated at the actual sites.
The added term is the **only** added old feature. It is an actual
nonzero discrepancy at every late \(A(c^4)\) because \(Z(c^4)=0\)
and \(D(c^4)=c^4\). Row sums are the listed clocks.

Order the late \(X\) clocks as smallest, largest, then the others
in increasing order. Use zero-based indices \(0,\ldots,11\).
Let \(n_j=\prod_{k<j}(X-X_k)\) be monic Newton polynomials,
\(\Phi\) the triangular sample matrix with columns \(\Xi n_j\).
It is invertible by distinctness and live \(\Xi\). Let
\(v=\Phi^{-1}\sigma,\ f=\Phi^{-1}F\), and
\[
              \pi_j=b_L^T\Phi_j/\eta
                         =[X^{11}]\operatorname{rem}_L(Q_2 n_j).
\]
All twelve \(v_j\) are live; \(\pi_j=0\) for \(j\le8\),
\(\pi_9=1\), and \(\pi_{10},\pi_{11}\ne0\).

Start with the lower-bidiagonal Newton coefficient operator
\(C_{jj}=a_j,\ C_{j+1,j}=\beta_j\).
Set \(\beta_j=0\) through \(j=7\) and \(\beta_8=1\). Use successively
\[
  a_j=(f_j-\beta_{j-1}v_{j-1})/v_j,\qquad
  \beta_j=1+(X_j-a_j)\pi_j/\pi_{j+1}\quad(j=9,10)
\]
with the initial missing term zero. Thus \(Cv=f\), i.e.
\(N\sigma=F\) for \(N=\Phi C\Phi^{-1}\). The same formulas give
\(b_L^TN=b_L^TX\) on Newton inputs \(j\le10\), by
\(X n_j=n_{j+1}+X_jn_j\), with \(n_{12}=L\) zero on the
late sites. The last read follows from the scalar integration
\(b_L^TF=b_L^TX\sigma\), because \(v_{11}\ne0\).

There are three further **causal** high-input variations. For
\((i,j)=(8,7),(9,8),(10,9)\), let \(K\) have
\(K_{ij}=1,\ K_{ii}=-v_j/v_i\) and row 11 equal
\(-\pi_i/\pi_{11}\) times its row \(i\); all other entries are
zero. Each \(Kv=0,\ \pi^T K=0\), so the two earned
reads are preserved. A nonsingular three-by-three system
chooses the variations to make
\[
  D_1=N^T(b_L X)-b_L X^2/2\quad\hbox{annihilate}\quad B, BX, BX^3 .
\]
The coefficient arrays use (3), so all divisions are guarded.
The same \(D_1\) kills \(\sigma=-2BB'\) from
\(N\sigma=F\) and \(b_L^T X F=b_L^T X^2\sigma/2\).
Consequently \(D_1\perp BP_3\). The constructed \(N\) is
lower triangular and still maps \(\Xi P_j\) to
\(\Xi P_{j+1}\) for \(0\le j\le7\): on those Newton columns
only rows \(j,j+1\) occur, including the paid variation at
\((8,7)\). No stronger Newton degree cap is needed for this result.

## 4. Actual rooted scope and a strict order-ten failure

By old decoder exactness through size five, (4) makes late
stage profiles scalar through size five. In size six a true
stage vector has its scalar part plus a constant times \(\Xi\)
on the late sites. The only possible new child at that grade
has size five. For a child of size six, its old decoded
difference is a multiple of the actual \(\sigma\) line;
\(N\sigma=F\) cancels this in its late primitive. The remaining
error is in \(\Xi P_1\), by the actual \(N\Xi\) flag, whereas
at a size-five child the primitive error is a constant times
\(\Xi\). The three old copies are pure through size seven and
\(\Xi\) vanishes there.

At a root through size fourteen with all children of size
at most six, at most two child primitives can carry new error.
Expanding the actual product gives linear terms in \(\Xi P_8\)
and quadratic terms in \(\Xi^2 P_3\): a marked child of size
\(m=5,6\) contributes degree at most \(m-5\) outside its
\(\Xi\) factor. The moments kill all these terms. This proves
the asserted shallow rooted conditions, including clock padding
within the same total grade.

For the remaining ordinary conditions through nine, true
old-copy evaluation and integration and scalar quadrature give
for \(j=0,1\) and arbitrary input \(u\)
\[
 b^T X^j A u-b^T X^{j+1}u/(j+1)=D_j^T Z(u).
\]
The new term cancels because \(b_L^T X^j\Xi=0\).
Here \(D_0=0\) and \(D_1\perp Z_{\le7}\): the residuals
through seven are in \(BP_3+\Xi P_1\), using the actual old
size-six \(\sigma\) and size-seven bands and the new primitive
description. The Newton action kills the extra \(\Xi P_1\)
test for \(D_1\) by the linear moments. To finish, induct on
rooted size with an additional clock polynomial pad, total
grade at most nine. If a child has size at least seven,
it is unique and its siblings, if any, are leaves. After
combining those clock factors with the pad, only \(j=0,1\)
are needed, with \(j=1\) restricted to a size-seven child.
The identity above replaces the weighted primitive by the
corresponding scalar primitive of the pad on the smaller child.
The resulting degree increase by one is within the induction
budget. When there is no such child the shallow proof applies.
Thus all ordinary conditions through nine follow.

A literal order-ten tree with its root children the size-seven bush
and two leaves has normalized defect
\[
                    70\, b^T[c^2\odot A(c^6)]-1>0 .
\]
This strict Arb guard is about \(0.1593795270\), proving exact
order nine on the same literal tableau. Independent interval
enumeration encloses all 486 rooted conditions through size
nine and 4,662 further shallow ones through size fourteen.
The exact equalities were established above, not inferred from
an interval containing zero.

## 5. Every suffix with scalar purity through size five is excluded at order fourteen

Keep the literal old bank, twelve distinct live late sites disjoint
from the three old weighted copies, and five zero old weights.
Weights and late abscissae are otherwise free. Suppose the late
stage profiles are actually scalar through size five. The true old
span through size four is exactly
\(\langle1,c,c^2,c^3,h\rangle\): the old \(A_{\rm old}c=c^2/2\)
reduces every size-at-most-four input to these, and the genuine
cubic defect \(h\) supplies the last direction. These belong to
the independent old dictionary \(1,c,\ldots,c^5,h,ch\).

Comparing the old taps of any candidate suffix with
\(\mathcal E J_cD-N\mathcal ED\) shows that their difference
vanishes on that true old span. Indeed the associated actual
late inputs and late primitives are scalar by the assumed
purity through five. Thus the complete extra part is a linear
combination of three raw response columns,
\[
       \kappa_4[c^4]D(v_{\rm old})
       +\kappa_5[c^5]D(v_{\rm old})+\kappa_h\,\ell(v_{\rm old}),
\]
where \(\ell\) is dual to \(ch\) in the complete dictionary.
The actual vectors \(c^4,\ c^5,\ c A(c^2)-c^4/3\) isolate these
responses, respectively. They have \(Z=0\): the bushes are
scalar, and the third has late values zero and old values \(ch\)
annihilated by \(D\). They are actual rooted inputs or linear
combinations thereof through size six.

For a true order-fourteen tableau compare the weighted primitive
and one-higher clock primitive on each of those three inputs.
The old-copy identities and scalar exactness give the usual
difference \(D_j^TZ\) plus the three added weighted response
moments times their functionals. Since the three inputs have
\(Z=0\), each response has zero weighted moments through \(j=7\).
Also \(BP_3\subset Z_7\) independently of all three responses:
the four actual shallow test trees displayed below have children
of size at most four, so the late profiles are pure there and
the old determinant is unchanged. For arbitrary \(u\), the
difference \(Z(Au)-NZ(u)\) is a polynomial in \(BP_3\) plus the
three indicated responses times their functionals. On the
three isolating inputs separately this implies
\(\kappa_4,\kappa_5,\kappa_h\in Z_7\).

Hence for \(m\ge8\) the actual transport sends
\(N^T Z_m^\perp\subset Z_{m-1}^\perp\), because the polynomial
remainder and all three added responses are in \(Z_m\).
Clock padding is unchanged, and the weighted moments just proved
give the true \(D_j\perp Z_{13-j}\) through \(j=6\). With
\(BP_3\subset Z_7\) these are precisely the hypotheses used in the
[repeat-free fold obstruction](../dirk14-repeat-free-fold-rank-obstruction/README.md)
to force its prohibited four-mark flag. The given causal suffix
therefore cannot have order fourteen, whatever its late weights,
late distinct clocks, or degree of added response. To evade this
conclusion without changing the old bank or the live distinct-site
assumptions, a primitive of a size-four (or smaller) child must
already deviate.

## 6. Direct degree-ten/eleven rank closure and a degree-twelve diagnostic

Keep the same old three-copy decoder and its actual shallow
ranks. Allow any real late-to-late causal \(N\) in (4),
optionally an arbitrary extra response to \([c^5]D\), and
any twelve distinct live late labels disjoint from the old
copies, with no fixed numerical weights. Suppose order fourteen.

The two actual size-six inputs \(c^2 A(c^2)\) and \(A(c^4)\)
isolate \(\sigma\) and \(\Xi\) in \(Z_{\le6}\). The first has
pure late values, and its old decoder error is nonzero on the
\(\sigma\) line: explicitly it is, up to sign, \(D(c^2h)\)
for the genuine old cubic defect \(h\). The replay certifies
its nonzero degree-five coordinate. The second residual
is \(\Xi\) plus an old \(\sigma\) multiple. Both remain true
regardless of \(N\) or the optional degree-five response.
The four true shallow size-seven inputs
\(c^6,c^3 A(c^2),c^2 A^2(c^2),(A(c^2))^2\) do not use
the released feature and still span \(BP_3\) on residuals,
by their verified old determinant. The literal old evaluations
give \(Z(Xu)-X Z(u)\in BP_3\) for all inputs \(u\).
Therefore by padding,
\[
              BP_{m-4}+\Xi P_{m-6}\ \subset Z_{\le m},
                                  \qquad 7\le m\le11 .
\]

Now \(\Xi=B R\), so if \(\deg \Xi=10\) or \(11\) the sampled
space \(BP_7+\Xi P_5\) is all of \(\mathbb R^{12}\):
after dividing the samples by live \(B\), \(P_7\) and
the polynomial \(R\) times suitable consecutive monomials
span \(P_{11}\) by their leading terms. Thus \(Z_{\le11}\)
has full rank. At order fourteen the true primitive comparisons
force \(D_1=D_2=0\) on this whole space. Their full-input
identities follow from (4) by scalar integration by parts;
the weighted added responses vanish by testing the literal
bushes \(c^4,c^5\) (these test the two coefficients
separately). On the first reversed position with nonzero
\(X_i\) the two equations for the diagonal give \(X_i/2\)
and \(X_i/3\), since all earlier clock-weighted entries
vanish. This is impossible. For the particular degree-ten
fixture above, \(BP_6+\Xi P_4\) already fills \(Z_{\le10}\);
all its \(X_i\) are nonzero, so \(D_0,D_1\) even preclude
ordinary order twelve in that chart.

For the direct rank test alone at degree twelve, write \(R=\Xi/B\) monic of degree nine
after harmless scaling. To avoid the same full rank at
\(Z_{\le11}\), a nonzero annihilator of \(BP_7+\Xi P_5\)
has cofactor form \(Q_3(X_i)/(B(X_i)L'(X_i))\) with
\(\deg Q_3\le3\); its second family of tests says
\(\operatorname{rem}_L(R Q_3)\in P_5\). Hence \(Q_3\)
has degree three and can be taken monic, and necessarily
\[
                           L=R Q_3+T_5,\qquad T_5\in P_5 .
\]
The separate squared moment in (2) now forces \(Q_3\mid Bp\).
Indeed divide \(Bp=A Q_3+C,\ \deg A,\deg C\le2\); then
\(p\Xi\equiv R C-A T_5\pmod L\), of degree at most eleven.
It belongs to \(P_7\) only when \(C=0\). In particular
\(Q_3\) must share at least one factor with the old \(B\).
This is just a necessary geometry for avoiding this one rank
obstruction; Section 5 still excludes this full repeat-free
architecture.

## Replay

From this directory with SymPy and python-flint:

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The replay tightens the original common-root box about its same
rational center and uses the same density-root brackets. By
uniqueness in the original box these are the same exact old
copy clocks, not new floating approximations. No library or
native Lean claim is made.
