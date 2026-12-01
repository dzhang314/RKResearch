# Two exact last-row compression obstructions for the real 21-stage method

Start with the literal [verified real ERK12 tableau in 21 stages](../erk12-twenty-one-real/README.md). The two statements proved here are:

* Keep the first 19 stages and replace the last two by one arbitrary strict stage. The result cannot have ordinary order twelve.
* Keep the first 18 stages and replace the last three by two arbitrary strict stages. The result cannot have ordinary order twelve.

In both statements **all output weights may change**, including the original zero weights, and the new stages may have arbitrary real abscissae and incoming taps consistent with strict chronology. It suffices that the retained stages keep their actual derivative profiles through size eleven; their numerical rows need not literally stay fixed. The statements do not exclude modifications of those retained profiles, alternative splices, or a real 20-stage method in general.

## The exact profile ranks

Let \(A,b,c\) be the certified 21-stage data, numbered from one, and let \(C=\operatorname{diag}(c)\). Write \(\Phi_t\) for the true original rooted derivative vector. Starting with \(\Phi_\bullet=\mathbf1\), the verifier computes
\[
 \Phi_{[t_1,\ldots,t_k]}=\prod_j A\Phi_{t_j}
\]
on the emitted literal, with products entrywise. Up to size eleven the independently generated shape counts are \(1,1,2,4,9,20,48,115,286,719,1842\). The 21-vector square minor chosen by a first-place chronological scan has determinant residues \(97\) and \(62\) modulo 137 at the two split roots \(v=36,s=\pm6\). The first 20 of the same tree vectors have size at most ten; their minor omitting raw coordinate 1 has residues \(42\) and \(12\).

Both split evaluations are useful: one does not need to assume that the secondary quadratic algebra is a field. For a chosen determinant \(F(v,s)\), its quadratic norm \(F(v,s)F(v,-s)\) is a rational-polynomial residue in the irreducible degree-28 base field of the original certificate. Its modular value is a product of the two nonzero residues. All evaluated denominators are units at 137. Thus the norm is nonzero in the base field and the same determinant is nonzero at the oriented real embedding. In particular \(V_{\le11}=\mathbb R^{21}\), and the span \(W\) of the **selected 20** size-at-most-ten profiles has codimension one. We do not need an upper-rank claim for the full \(V_{\le10}\). Let \(\mu\) generate \(W^\perp\), normalized by \(\mu_1=1\); the indicated minor gives this normalization.

The true rooted mechanism used below is a leaf added **at the root**. Each such operation multiplies an actual derivative vector by \(C\). Therefore an ordinary order-twelve tableau pays the equations for \(Q(C)\Phi_t\) whenever \(\deg Q+|t|\le12\). The right hand sides of these identities agree between the original and any proposed replacement with the same order.

## Replacing two by one

Let \(d\in\mathbb R\) be the new stage's clock. For all true trees of size at most eleven, compare the two weighted payments of \((C-d)\Phi_t\). The new stage is killed even if its derivative values differ. On the original 21 coordinates, the vector of payment differences has entries \((b'_i-b_i)(c_i-d)\) at the 19 retained stages and \(-b_i(c_i-d)\) at the last two. It annihilates \(V_{\le11}\), hence is zero. Both omitted weights are nonzero and their clocks are distinct, which would require both to equal \(d\). The literal replay checks these guards. In particular merely changing the last two rows into a single optimized row, with output reweighting allowed, cannot save the stage.

## Replacing three by two

Let \(d_1,d_2\) be the proposed new clocks in actual chronology, and put \(P(X)=(X-d_1)(X-d_2)\). For every tree vector in \(W\), compare the two payments after multiplication by \(P(C)\). The new rows are killed; the vector of payment differences on the original 21 coordinates belongs to \(W^\perp\). Its entries at the dropped positions \(i=19,20,21\) are \(-b_iP(c_i)\). All three \(b_i\) are nonzero and the three clocks are distinct. Consequently, the proportionality to \(\mu\) cannot have scalar zero, since a monic quadratic cannot vanish at three distinct clocks. The only possible \(P\) is the monic normalization of the quadratic interpolant \(Q\) with
\[
 Q(c_i)=\mu_i/b_i,\qquad i=19,20,21 .
\]
The outward replay certifies nonzero leading coefficient, positive discriminant, and two separate root intervals \((0.499,0.501)\) and \((0.999,1.001)\). It **does not** assert that the roots equal the rounded midpoints.

There is also a causal test on the first new stage. For each tree \(t\) selected in \(W\), compare the two outputs on the unary parent \([t]\), multiplied by \(C-d_2\). This uses only trees of size at most twelve and kills the second new row. The first new row is strict and can read only the first 18 actual derivative coordinates of \(\Phi_t\), so the row of linear coefficient differences against \(\Phi_t\) again belongs to \(W^\perp\). Its last three coefficients, up to a common sign, are
\[
\begin{split}
 R_{19}&=b_{20}(c_{20}-d_2)A_{20,19}
             +b_{21}(c_{21}-d_2)A_{21,19},\\
 R_{20}&=b_{21}(c_{21}-d_2)A_{21,20},\qquad R_{21}=0.
\end{split}
\]
These count the actual chronological incoming taps, not formal clock evaluations. A necessary condition is \(\mu_{20}R_{19}-\mu_{19}R_{20}=0\). Evaluated on the outward-enclosed quadratic roots (not on representative decimal clocks), this minor lies in \((-0.137,-0.136)\) for the root near \(1/2\) and in \((0.136,0.137)\) for the root near 1. Both possible terminal clock placements fail. The reasoning does not demand that any new stage weight be nonzero.

## Replay

From the named real 21-stage source packet generate its canonical literal, then pass the gzip file as an argument here:

    python3 -B ../erk12-twenty-one-real/build21.py --emit /tmp/literal21.json.gz
    python3 -B verify.py /tmp/literal21.json.gz
    sha256sum -c MANIFEST.sha256

The verifier checks the canonical *uncompressed* literal SHA-256 before use. The full run uses Python 3 and python-flint for outward Arb enclosures, independently brackets the chosen root of the base polynomial, and evaluates the actual selected rooted profiles before the two linear solves. The option `--rank-only` verifies the two finite split places and the two-to-one result using only the standard library and the certified base field. The exact conditions matched are original rooted order conditions, not a fit to a shortened test set or a rounded tableau.
