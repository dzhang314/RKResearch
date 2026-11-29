# A sole internal ghost at width eighteen with \(f_6=7\) cannot have a live quadratic defect

**Scope.** Assume a strict real ordinary order-twelve tableau of width
eighteen, exactly one internal zero output weight at physical \(g\), and
\(f_6=7\). Then its actual quadratic pure
\(d=Ac-c^2/2\) is supported entirely at \(g\). In particular \(g=2\)
and \(d=d_2e_2\ne0\). This excludes the whole \(Bd\ne0\) subchart,
not the other \(f_6=7\) branch or wider zero-weight strata.

As usual \(B=\operatorname{diag}(b)\), \(C=\operatorname{diag}(c)\),
\(Y=I-C\), and grade is rooted tree size minus one. A living row
means \(b_i\ne0\). The grade-five pure ghost ingress gives
\(f_5=5\) and \(e_g\in F_5\). Let the actual numerical bank be \(E_j\),
its genuine zero-model part \(F_j\), and the actual backward
annihilator generation \(L_j\). All grades through six are separated
by the anchored scalar Gram, as in the
[paid floor](../../lower-bounds/paid-beta/05-PAID-ORDER-TWELVE.md)
and [pure ghost ingress](../erk12-eighteen-pure-ghost-ingress/README.md).

## 1. Exact masks from the backward flag and one extra pure direction

The rank \(E_6=14\) and the backward lower rank force
\(L_5=\operatorname{Ann}(E_6)\) of rank four, \(bA=bY\),
and the sharp ranks \(\dim L_j=j-1\) for \(1\le j\le5\).
Also \(BF_5=L_5\), by the actual pairings and its rank four
(the sole ghost axis accounts for the kernel). The terminal
is live by trimming and the width floor, and \(c_{18}=1\).
Write \(h=2bYA-bY^2\). The actual
[sharp backward quadratic noninvariance](../../lower-bounds/proof-dependencies/pass0045_q6_odd.md#completion-second-off-node-precedes-completion-of-a-or-a-never-completes)
gives \(h\) at least two distinct marked clocks, and \(L_2=\mathbb R h\).
The outgoing Hermite gains of two at \(L_3,L_4\), with only one
available dimension at the next grade, make these spaces
noninvariant. Comparison with their paid clock shifts therefore gives
\(L_j=hP_{j-2}(c)\) for \(j=2,3,4,5\).
If \(L_5\) were \(C\)-invariant, so would be \(F_5\):
\(BCf\in BF_5\) for each \(f\in F_5\), and the preimage discrepancy
is in \(\ker B=\mathbb R e_g\subset F_5\). The forward Hermite
gain out of an invariant grade-five pure space is three, contrary to
\(f_6=7\). Thus \(h\) has at least five distinct living marked clocks.

Choose \(w_i=h_i/b_i\) on living rows and \(w_g=0\).
It is an actual \(F_5\) member, obtained by lifting \(h\) and
subtracting the genuine axis. Consequently, with \(N\ge5\)
distinct head labels (where \(w\ne0\) on a living row),
\[
                 F_5=\mathbb R e_g+wP_3(c),\qquad
        \mathbb R e_g+wP_4(c)\subset F_6
\]
and the second span has dimension six. We do **not** make
that second inclusion an equality, or assume that all of \(F_6\)
is zero at the terminal. By paid products with \(e_{18}\) once
it is selected below, \(w\) is zero at the literal terminal;
it is also zero at the literal origin by genuine purity.

The full \(E_6,\ldots,E_9\) have ranks 14,15,16,17.
Indeed \(L_5=\operatorname{Ann}(E_6)\) is noninvariant, so
\(E_6+CE_6\) gives at least one new direction; \(L_4\) gives the
opposite cap. Thereafter the same argument applies to the
full backward annihilators \(L_4,L_3\) and their noninvariance.
It also makes \(L_j=\operatorname{Ann}(E_{11-j})\) at
\(j=2,3,4,5\). The full \(L_5=BF_5\) is zero at the
origin because every genuine pure is, and zero at the terminal
from the true backward residual generators (last column of \(A\)
and \(Y_{18}\) are zero). Thus the literal axes \(e_1,e_{18}\)
both belong to \(E_6\). Their weights are nonzero, and the
grade \(6+5\) test against \(e_{18}\) proves the promised
terminal vanishing of \(F_5\).

Suppose \(Bd\ne0\). The three actual clock shifts of the grade-two
\(d\) through \(F_5\) compare on the at least five head labels:
its head representative has degree zero. Indeed each consecutive
comparison of a \(P_3\) representative with its shift has degree
at most four; comparing on five labels gives polynomial identities
and forces the indicated successive degree decreases. Thus the
living projection of \(d\) is a nonzero constant times \(w\).
The one genuine clock shift of \(d^2\in F_4\) through \(F_5\)
in the same way leaves head degree at most two. Hence there
is a nonzero polynomial \(P\) of degree at most two with
\[
    d_i=P(c_i)\quad\text{at every living head row},\qquad
    d_i=0\quad\text{at every other living row}.
\]
Call the latter living rows dormant. The literal two endpoints
are dormant. Further, the \(j-1\) independent living shifts of
\(d\) through each grade \(j=2,3,4,5\) give
\(BF_j=L_j\), by the full caps already proved.

## 2. Genuine weighted reverse tests on the living set through grade five

The restriction operator \(R\) below just omits the one ghost
coordinate; it is not a claim that the remaining forward tableau
has order twelve. Let \(A_{LL}\) be the literal living submatrix,
\(B_L\) the invertible living weight diagonal, and
\(\widetilde A=B_L^{-1} A_{LL}^{\top} B_L\).
In reverse chronological order \(\widetilde A\) is strict and its
actual row sums are \(Y1\) by \(bA=bY\).

For any original pure \(z\in F_j\) with \(j\le4\),
\(\widetilde A R z\) is the restriction of an original
\(F_{j+1}\) pure. To prove this for \(j\ge2\) (the smaller
pure spaces are zero), test against any \(x\in E_{10-j}\)
under the living \(B_L\) pairing:
\[
  \langle \widetilde A Rz,Rx\rangle_{B_L}
       = \langle z,Ax\rangle_B - x_g\langle z,Ae_g\rangle_B
       =0 .
\]
The first term costs \(j+(11-j)=11\); the second is paid since
the true \(Ae_g\in F_6\) and \(j\le4\). The full annihilator
on living coordinates is the restriction of \(BF_{j+1}\):
its full original row space annihilates \(E_{10-j}\), is
\(L_{j+1}\) by §1, and is zero on the ghost. This identifies
the pure restriction. For scalar columns \(Y^k1\), \(k\le4\),
the projected reverse primitive errors are exactly the living
weighted backward rows, in the corresponding \(L_{k+1}=BF_{k+1}\)
(or zero at \(k=0\)). By linear combination, through these
grades every projected original pair advances by \(\widetilde A\)
with its reflected scalar primitive and a true original pure
restriction. In particular the projected defects vanish at
every living dormant row through grade five.
No weighted reverse equivalence at higher grade is used.

The actual reverse quadratic defect is
\(B_L^{-1}R(h^\top)/2\). It is a nonzero constant times the
projected original \(d\), so its living head read at \(Y\)
fits a nonzero scalar multiple of \(P(1-Y)\). Denote that
polynomial by \(\widetilde P(Y)\).
There are at least five distinct ordinary numerical clock labels
among the living dormant rows, as follows even before any
reverse calibration:
\[
 \int_0^1 P(X)f(X)\,dX=
       \sum_{i\ {\rm dormant}} b_i P(c_i) f(c_i)
                 \quad(\deg f\le9).
\]
This follows from the true test with \(P(c)-d\) and the
actual ghost weight zero. If there were at most four labels,
let \(K\) be their monic hull; it includes \(0,1\).
The exactness gives ordinary orthogonality of \(PK\) against
degrees through \(9-\deg K\). For \(\deg K\le3\) this
contradicts its own positive square. For \(\deg K=4\) it
has degree at most six, so must be proportional to \(L_6\)
or zero. Neither possibility has its actual endpoint zeros
and is nonzero. This proves the count, including when one
of the weights or clocks of a nonliteral peer is unusual.

In the true reverse chronology, take the first dormant nonzero
clock \(v\) and the first other distinct nonzero dormant clock.
Both physical rows occur before the reverse terminal, since
there are at least three distinct dormant clocks besides 0 and 1.
At \(v\) the genuine inputs
\(Y(\widetilde P-\widetilde d)\), \(Y^2(\widetilde P-\widetilde d)\)
are zero at all strict predecessors: at old head rows the
fit holds, and previous dormant reads have clock zero.
Their reverse advances, of grades four and five in the
projected bank, have no pure remainder at this dormant row.
The two vanishing primitives force a quadratic and, up to
nonzero scalar, precisely
\[
        P_v(Y)=Y^2-\frac65 vY+\frac3{10}v^2,\qquad v\ne0.
\]
This follows from the two moment rows after scaling by \(v\);
in degree at most one their determinant is nonzero.
The next new dormant read pays the actual masked input
\(Y(Y-v)(P_v-\widetilde d_{\rm normalized})\), still grade four,
so its clock is \(3v/4\) by
\[
           J[Y(Y-v)P_v](y)=\frac{y^2(y-v)^2(4y-3v)}{20}.
\]
Both new clocks have nonzero \(P_v\) (respectively \(v^2/10\)
and \(-3v^2/80\)). These are numerical chronological tests
on the actual living reverse, not an order theorem for it.

## 3. The exact small and large head exits

If \(N\le10\), the paid \(b C^j d=0\), \(0\le j\le9\), force
each living head fibre to have weighted first pool zero, by
Vandermonde. All its living \(d\) are the same nonzero
\(P(c)\), so its **ordinary** pool vanishes and it uses at least two
living physical slots. Therefore the dormant weights themselves
are an ordinary scalar quadrature through degree eleven.
It requires at least seven distinct dormant clocks including
the actual endpoints: with at most six, the test
\(X(1-X)\prod_{\xi\ne0,1}(X-\xi)^2\) is positive in integral
and zero at every represented node, with degree at most ten.
There are only seventeen living physical rows and \(N\ge5\),
so there are exactly five head pairs and seven distinct
dormant singletons. Their scalar nodes are precisely the
Lobatto grid: divide the dormant hull by \(X(1-X)\)
and apply the degree-four Jacobi orthogonality tests.
Hence \(v,3v/4\) would both be roots of \(D\), impossible
by the exact split-prime ratio check modulo 181.

Now suppose \(N\ge11\). If there are exactly five distinct
dormant labels, their hull has the form \(X(X-1)S_3(X)\).
The degree-nine \(P\)-weighted rule above forces \(P S_3\)
to be proportional to \(D\) by the five Jacobi moment tests.
The projected reverse \(P_v\) therefore divides \(D\) and
\(v\) is a nonzero D-root omitted from \(P_v\), by reflection
and the nonzero value \(P_v(v)\). This contradicts the
[already checked fixed omitted-factor primitive](../erk12-eighteen-aligned-endpoint-fit/README.md),
since \(J[YP_v](v)=0\). There are therefore at least six
dormant labels, hence exactly eleven distinct living head
singletons and six distinct living dormant singletons.
In particular both reverse calibrated dormant rows really
are nonliteral endpoints and have physical clocks distinct
from 0 and 1.

The genuine separated grade-six models of the literal
\(e_1,e_{18}\) are respectively
\[
  P_0=\alpha[-(1-X)D]+(1-\alpha)L_6,\qquad
  P_{18}=\beta XD,\qquad
     \alpha=42b_1,\ \beta=42b_{18}.
\]
Their anchored moments through degree five give this:
\(L_6\) has zero ordinary moments there and normalizes the
physical origin; the displayed \(D\)-profiles have their
ordinary endpoint reads with weight \(1/42\), e.g. by fixed
Lobatto exactness. Neither formula assumes terminal purity
of \(F_6\). The models are independent by evaluation at zero
and \(b_{18}\ne0\). Since the measured \(F_6\) contains
\(\mathbb R e_g+wP_4\) with codimension one, take a nontrivial
linear combination of these two pairs with pure remainder
in that span, canceling their single other coordinate.
Its nonzero scalar model \(F\) lies in
\(\operatorname{span}(L_6,D,XD)\). At a living dormant
nonliteral endpoint row it reads zero, because both the
model vector's pure remainder and the literal combined
coordinate vector vanish. At every living head row it reads
\(P(c)R_4(c)\) for some polynomial of degree at most four,
because \(w\) is a constant multiple of \(d\) there.
Their eleven distinct labels force the exact polynomial
factorization \(P\mid F\) (the compared degrees are at most six).
Reflect to \(Y=1-X\), preserving the same three-dimensional
polynomial space. There is now a nonzero \(F\) in that space
such that
\[
             F(v)=F(3v/4)=0,\qquad P_v\mid F .
\]

The two necessary \(3\times3\) minors using the two
coefficients of the remainder modulo \(P_v\) and respectively
the evaluations at \(v,3v/4\) are nonzero scalar multiples
of \(v^2 p(v)\) and \(v^2 q(v)\). The companion exact replays
compute \(p,q\) of degree twelve and verify their coprimeness
modulo 13 with degree preserved on both. Their nonzero
leading residues are \(-1,5\), and a polynomial Bezout
identity modulo 13 then implies a nonzero characteristic-zero
resultant. As \(v\ne0\), the two minors cannot both vanish.
This contradiction closes the large head chart.

Thus \(Bd=0\). Ordinary order and the established width
floor force \(c_2\ne0\), since otherwise row two duplicates
the origin and can be merged. So \(d_2=-c_2^2/2\ne0\)
and \(g=2\), exactly as stated. The proof still makes no
claim on the all-ghost quadratic defect chart. The companion
exact Python and portable Lean check the arithmetic gates,
not the rooted-order ingress.
