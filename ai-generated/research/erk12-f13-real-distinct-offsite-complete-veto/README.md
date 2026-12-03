# Complete order-twelve veto for the stated F13 plus six distinct live offsite raws

Under precisely the real row/source and attachment
hypotheses of the
[canonical-first/paired-rank theorem](../erk12-f13-real-paired-rank-three-necessity),
there is **no full order-twelve attachment**. This holds
for every permissible old primitive-response rank:
the genuine rank-three forward entrance does not
need to be excluded by a separate clock search.
It covers signed or exterior real clocks and masses
under the stated distinct-live offsite requirements.
It is not a stage lower bound outside this topology.

## 1. The two polynomial spaces needed to test the h-residue

Use the preceding theorem's earned scalar exactness
through degree eleven, canonical first actual adjoint,
two distinct real old \(w=X(1-X)\) Jacobi zeros \(h,e\),
and nonzero second deviation
\[
 d_i=\frac{l(c_i)}{K(c_i)N_5'(c_i)}\quad(c_i\ne1),
 \qquad d_{\rm term}=0,\qquad 0\ne l\in\mathcal P_1 .
\]
No arithmetic formula for the higher scalar moment is
assumed initially. Write \(J_5\) for the monic \(w\)-Jacobi
polynomial, \(L_\alpha=\sum_s \mu_s^\alpha\ell_s\),
\(\widehat I\) for the combined scalar quadrature, and
\(I=\int_0^1\). In particular,
\[
 L_\alpha(0)=L_\alpha(e)=0\text{ for all }\alpha,\qquad
 L_\alpha(h)=0\ (\alpha=1,2,3),\qquad L_4(h)\ne0 .
\]
A raw response \(W_\alpha\) below means the actual
values \((U^\alpha+EL_\alpha)/(EK)\) *only on the five
nonterminal raw labels*. All relevant arguments of
\(\widehat I\) include either \(K=0\) on olds or
\(1-X=0\) at the raw terminal, so no unprovided
terminal \(W_\alpha\) value is used.

There is a nonzero lower \(W\). If both vanished, the
lower pure moment equations with \((1-X)\mathcal P_4\)
would send both independent lower old polynomials
into the one-dimensional continuous kernel \(XJ_5\),
impossible. Pick such a lower \(W\) and its old
polynomial \(L\). The exact paired spaces are
\(lW=\) constant for lower columns and
\(lW=\) affine for all delayed columns.
The pure equations, after removing the terminal,
give the common linear moment relation
\[
 I((1-X)X^iL_\alpha)=
       \widehat I((1-X)X^i K W_\alpha),
\]
for \(0\le i\le4\) on the lower and \(0\le i\le3\)
on the delayed columns. The right side is a finite
weighted read of the values at the nonterminal raw
labels, not an extrapolation off them.

We also use the following elementary continuous fact.
If \(G\in\mathcal P_6\) is \(w\)-orthogonal to
\(\mathcal P_3\) and \(G(e)=0\), then
\(G\in J_5\mathcal P_1\). Indeed the orthogonal space
has dimension three by positive definiteness, and
evaluation at \(e\) is nonzero there since \(J_4(e)\ne0\)
for consecutive monic Jacobi polynomials. The two
independent polynomials \(J_5,XJ_5\) already belong
to its evaluation kernel by their degree. This lemma
uses continuous positive integration, not signs of
any physical weights.

## 2. Nonconstant affine second numerator

If \(l\) has no root among the five raw labels,
the common delayed two-space is spanned by \(W\)
and the constant vector, because \(l\) is nonconstant
and \(W\) is a nonzero multiple of \(1/l\) there.
If \(l\) has a root at one of those labels, \(W\)
is instead a nonzero singleton at that label.
The delayed two-space is still spanned by it and
the constant vector: \(lW_{\rm delay}\) must be an
affine polynomial vanishing at the same label.
The zero there is never divided away. A root at
the terminal or anywhere off those labels is
included in the first branch.

Thus \(W_4=A W+B\) there. Subtract the pure
relations for \(i=0,\ldots,3\), and note
\((1-X)X^iK\) has degree at most eleven.
The polynomial
\[
 G=(L_4-AL-BK)/X
\]
has degree at most six, vanishes at \(e\), and
is \(w\)-orthogonal to \(\mathcal P_3\).
By the elementary fact, \(G(h)=0\). Its actual
value is \(L_4(h)/h\ne0\), contradiction.
This excludes all nonconstant \(l\) without a
leading scalar offset.

## 3. Constant nonzero affine second numerator

Here the nonzero lower \(W\) is a constant \(a\ne0\).
For \(i=0,\ldots,3\), the pure relations show
that \(G=(L-aK)/X\) meets the same continuous
kernel and degree conditions. Since \(K\) is monic
degree seven and \(L\) has degree at most six,
\[
             G=J_5(A-aX).
\]
Put \(\xi=\widehat I(X^{12})-I(X^{12})\) and
\(\Xi=I(wJ_5^2)>0\). The next lower pure relation,
at \(i=4\), now determines the unknown extra
scalar moment exactly. Indeed
\((1-X)X^4K\) has leading coefficient \(-1\)
in degree twelve, while
\(I(w X^4G)=-a\Xi\). The same moment difference
is \(-a\xi\) by pure payment and scalar exactness
through eleven. Therefore \(\xi=\Xi\).

The delayed nonterminal response is affine,
\(W_4=u+vX\). Put
\[
 G=(L_4-(u+vX)K)/X .
\]
It has degree at most seven, degree-seven
coefficient \(-v\), and vanishes at \(e\).
For \(i=0,1,2\) its \(w\)-moments vanish; the
\(i=3\) moment equals \(-v\Xi\), because the
quadrature argument has degree-twelve coefficient
\(-v\). Thus \(G+vX^2J_5\) has degree at most six,
still vanishes at \(e\), and is orthogonal to
\(\mathcal P_3\): the compensating \(X^2J_5\)
moments are \(0,0,0,\Xi\). The elementary fact
again forces \(G(h)=0\), contradicting its
nonzero literal value \(L_4(h)/h\).
The possibility \(v=0\) is included.

These two alternatives exhaust the actual nonzero
affine numerator. In particular the theorem does not
rely on nonzero third-mode rank, a specimen's delayed
targets, the unknown raw chronology, or any numerical
mesh count. Its endpoint applies only after the exact
row and root-span hypotheses in the preceding theorem.

## Replay

The short checker independently verifies the exact
Jacobi-space basis and both degree-twelve offset signs.
The proof of impossibility is the literal network and
polynomial argument above.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
