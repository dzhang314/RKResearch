# A true early defect cannot rescue the live distinct 8+12 three-copy fold

Take the literal [eight-row two-free-copy old bank](../dirk13-two-free-copy-eight-bank/README.md)
with forward scale \(a\ne0\) and ratio \(r=b/a\) in the regular
domain of its actual rational matrix and decoder. Also exclude the
three safe-rank exceptional ratios
\[
                (3r+5)(170r^2-165r+36)=0.
\]
Take **any** real, lower triangular twelve-row suffix,
with arbitrary actual old-to-new and new-to-new coefficients.
The old output weights are live on the three true copy slots
and zero on the five other old stages. The twelve new weights
are individually live and their clocks are distinct and disjoint
from the three old copy clocks. No separate profile purity,
clock signs, quadrature signs, defect model, or reverse
normalization is assumed. There is no ordinary order-fourteen
tableau in this guarded class. This is not a general width-20
DIRK lower bound: repeat/zero masses, a different old bank or
an exceptional safe-rank ratio remain outside it.

The new step is that actual order fourteen **forces all primitives
through input size four to be scalar on the late rows**. This
closes the remaining early escape not covered by the pure-first
fold argument. The [exact early-defect candidate](../dirk14-old-eight-actual-size-four-defect/README.md)
shows the three scalar marked moment families below are
simultaneously attainable; their obstruction here is an actual
original-tree rank, not inconsistency of those scalar moments.

## Actual linear, square and cubic tests

Use reflected \(X=1-c\), \(I(f)=\int_0^1 f(X)\,dX\), and
\(B=(X-1)(X-\alpha)(X-\beta)\), the monic hull of the three
old copy clocks. Scalar precision at order fourteen is
\(I(P_{13})\). For a child of size \(m\), write its actual
primitive vector on the weighted stages as its exact scalar
primitive \(c^m/\gamma\) plus a discrepancy \(\Xi\).
All three old copy values of \(\Xi\) vanish for \(m\le6\)
by the literal old bank. On the twelve late values the
individual signed weights \(w_i\) are live.
The original trees with \(k=1,2,3\) copies of that same child
and \(j\) leaves, of size \(1+km+j\le14\), give
\(b^\top \Xi^k P_{13-km}=0\) for each nonnegative indicated
degree. Subtract scalar precision and lower mixed terms
inductively, since the exact scalar primitive has degree \(m\).
At \(m=1\) the primitive is exact by the actual row sums.
For \(m=2\), the twelve late Vandermonde rows of \(P_{11}\)
force zero discrepancy.

For \(m=3\), the first \(P_{10}\) moments force
\(w_i\Xi_i=p/L'(X_i)\) for a nonzero **constant** \(p\) if
\(\Xi\ne0\), with \(L\) the monic late twelve-site hull.
This is exactly the leading-cardinal dual by dimension.
The \(P_7\) square moments then make the degree-at-most-eleven
interpolation polynomial for \(\Xi\) on the late sites be some
\(T\in P_3\). But \((1-X)(X-\alpha)^2(X-\beta)^2 T\) is a
legal first-test polynomial. It makes that test equal
\(I((1-X)(X-\alpha)^2(X-\beta)^2T^2)>0\) by scalar precision,
because the factor removes all three old sites. Contradiction.
Actual late stage profiles through size four are therefore scalar.

For \(m=4\), suppose some true primitive discrepancy is
nonzero. Use \(E\in P_{11}\) for its late interpolation.
The first, square and cubic degrees are \(9,5,1\), respectively.
The first test is equivalent to
\(w_i\Xi_i=p(X_i)/L'(X_i)\) for a nonzero \(p\in P_1\).
The other two tests say, again by exact leading-cardinal duality,
\[
 Q=\operatorname{rem}_L(pE)\in P_5,\qquad
 C_*=\operatorname{rem}_L(pE^2)\in P_9.
\]
Now \(p C_*\equiv Q^2\pmod L\); both products have degree
at most ten, strictly below 12. They are equal as polynomials.
For constant \(p\), this implies \(\deg Q\le4\); for a
linear \(p\), it implies \(p\mid Q\). In both cases write
\(Q=pT\) with \(T\in P_4\). At every site with \(p(X_i)\ne0\),
the actual discrepancy is \(T(X_i)\). If the same is true at
the possible linear root of \(p\), the strict positive test
above contradicts the first moments: its multiplier has
degree at most nine and its integral degree at most thirteen.

Hence \(p\) is linear with its root \(\xi\) an actual late site,
\(\Xi_\xi=0\) by live \(w_\xi\), and \(T(\xi)\ne0\).
At the other eleven late labels \(\Xi=T\), all nonzero by
the first cofactor relation. Further, \(T\) is nonzero at
**each** old copy label. Indeed \(I(T P_9)\) is represented
solely at the three old copies and \(\xi\), by subtracting
the first marked moments from scalar exactness. If \(T\) vanished
at any old copy, let \(H\) hull the remaining locked sites with
nonzero \(T\), at most three. If \(1\) remains, test with
\(T H^2/(X-1)\in P_9\). Its evaluations vanish on the supporting
set, but its integral against \(T\) is strictly negative.
If \(T(1)=0\), test with \((T/(X-1))H^2\in P_9\), also with
strictly negative integral against \(T\). These are polynomials
and do not require positive quadrature weights. Therefore
\(\gcd(T,B(X)(X-\xi))=1\).

## Original shallow rank and the full \(Z_{11}\)

Use actual original residuals
\(Z(v)=v_{\mathrm{late}}-ED(v_{\mathrm{old}})\), where \(D\)
is the old polynomial decoder and \(ED\) its evaluation.
Let \(Z_k\) be their span from true rooted inputs of size at
most \(k\). The four actual stage profiles
\[
        c^6,\qquad c^3\odot A(c^2),\qquad
        (A(c^2))^{\odot2},\qquad c^2\odot A(c^2)
\]
use only primitive inputs of size at most three. Their late
values are scalar and independent of any size-four primitive
defect. Their old-copy values are pure and their old decoder
residuals lie in \(BP_3\). In the normalized old scale the
determinant on coefficients of \(c^3,c^4,c^5,c^6\), in this
order, is
\[
 \frac{(3r+5)(170r^2-165r+36)}
 {1161216(3r-2)(16r-5)(5r^2-5r+1)(32r^2-32r+7)} .
\]
The replay evaluates only the literal old matrix and decoder
over \(\mathbb Q(r)\). These four polynomials span \(BP_3\).
The top four coefficients suffice since their difference
has three distinct old roots. Scaling by \(a\ne0\) and
reflection preserve rank, and late evaluation is injective.
True size-eight through eleven bushes have successive pure
leading coefficients and give \(BP_7\subset Z_{11}\).

The unary root of the true size-four input with discrepancy
\(\Xi\) has size five. Its old decoder is pure by the old
bank, so its actual residual is exactly \(\Xi\).
Appending zero through six leaves multiplies its stage vector
by the corresponding \(c\) powers. The difference between
this new residual and the same padded \(\Xi\) is an evaluated
polynomial of degree at most ten with the three old roots,
in \(BP_7\). Thus \(\Xi P_6\subset Z_{11}\).

The two spaces have full rank on the twelve late labels.
An annihilator of \(BP_7\) has entries
\(Q_3(X_i)/(B(X_i)L'(X_i))\) with \(Q_3\in P_3\).
Since \(\Xi_\xi=0\), annihilating \(\Xi P_6\) is the
eleven-site leading-cardinal form on \(K=L/(X-\xi)\):
\[
             Q_3(X)T(X)=B(X)(X-\xi)S_3(X)
                  \quad\hbox{on the eleven \(K\) sites}
\]
for some \(S_3\in P_3\). Both sides have degree at most
seven, so this is a polynomial equality. Coprimality
forces a monic quartic to divide \(Q_3\), proving \(Q_3=0\).
Hence \(Z_{11}=\mathbb R^{12}\) if such a defect exists.

## Weighted old taps cancel without assuming a fold

For an arbitrary suffix write its actual old tap block as
\(JD-NED+R_{\mathrm{old}}\), defining the correction with
no restriction. Here \(JD\) is the forward primitive of the
literal decoder and \(N\) is the actual new block.
The true \(D_j=N^\top(w X^j)-wX^{j+1}/(j+1)\) lifts to
\[
 (-(ED)^\top D_j + R_{\mathrm{old}}^\top(w X^j),\ D_j)
\]
by scalar exactness and integration by parts for the
degree-five decoder. The old copy primitive rows are
the integrated coordinate evaluations, including the old
\(c=0\) row. Each lifted vector vanishes on actual inputs
through size \(13-j\): compare a padded original parent
to the same integrated polynomial clock weights on its child.

Now the actual polynomial bushes \(1,c,\ldots,c^5\) all
have \(Z=0\). So do the true vector \(h=A(c^2)-c^3/3\)
and its leaf-padded \(c\odot h\): their late values are zero
by forced size-three purity, and the old decoder annihilates
\(h,ch\). All eight inputs have size at most six, and their
old projections form the invertible true dictionary
\(1,c,\ldots,c^5,h,ch\). Thus the weighted
\(R_{\mathrm{old}}^\top(w X^j)\) term vanishes for all
\(0\le j\le6\) by the actual tests. In particular
\(D_j\perp Z_{13-j}\) is earned without imposing any extra
old-response model.

A true size-four defect and full \(Z_{11}\) would force
both \(D_1=D_2=0\). At the last physical nonzero \(X\)
there is a live weight and all later nonzero-clock terms
are absent. Its diagonal tap would have to be both \(X/2\)
and \(X/3\), impossible. Thus all size-four primitives
are scalar and all late profiles through size five are pure.

## Completion with the existing repeat-free rank obstruction

The pure-through-five reduction uses no numerical clock tuple.
The true old span through size four is exactly
\(1,c,c^2,c^3,h\) since old \(Ac=c^2/2\).
All corresponding late inputs and primitives are now pure,
so \(R_{\mathrm{old}}\) kills that span. The remaining three
response directions are isolated by \(c^4,c^5,ch\), actual
inputs through size six with \(Z=0\).
The difference \(Z(Av)-NZ(v)\) is a polynomial in \(BP_3\)
plus \(R_{\mathrm{old}}v_{\mathrm{old}}\): the polynomial
vanishes at the true evaluated and integrated old copies
and has degree at most six. For each isolating input the
true unary root has size at most seven. This puts the three
response directions in \(Z_7\), with \(BP_3\) already paid.
Thus \(N^\top Z_m^\perp\subset Z_{m-1}^\perp\) for \(m\ge8\).
Clock padding differs by \(BP_{k+2}\) for \(X^k\), by degree
and the same three old roots; this gives all required graded
padding transfers. The pure bushes similarly give
\(BP_{m-4}\subset Z_m\) for \(m\ge7\).

These are the adjoint and dimension premises used by the
[repeat-free rank obstruction](../dirk14-repeat-free-fold-rank-obstruction/README.md):
its unary identity is only used through the stated transfer,
so the \(Z_7\) correction is harmless. Its four-mark
contradiction now applies to every such suffix. This
completes the guarded arbitrary-tap result with no scalar
slack sheet or prescribed old scale.

## Replay

    python3 -B replay.py
    sha256sum -c SHA256SUMS

SymPy and the literal old generic-eight.json at the linked
sibling location. The script checks the exact safe determinant
and finite degree/column budgets, not a numerical candidate
or a native Lean theorem.
