# The full characteristic-seventeen screen for the eight-weight rank-four chart

Consider the [rank-four mask, eight-weight case](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fourth-obstruction/README.md) in the normalized real width-twenty DIRK14 seven-pair window \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\). In this note the eight actual weighted clocks are nonzero, so the literal unweighted origin is not accompanied by a separate weighted zero class. Write the ordinary weighted hull, up to its fixed leading coefficient, as \(L_8+\lambda L_7+\mu L_6\).

**Theorem.** Let \(K=\mathbb Q(\lambda,\mu)\), and let the splitting-field group of this hull over \(K\) act transitively on ordered tuples of four distinct roots. This includes \(S_8\) and \(A_8\). If \(K\) has a valuation of residue characteristic \(17\) at which \(\lambda,\mu\) are integral with residues in the prime field \(\mathbb F_{17}\), no tableau in this chart exists. In particular a rational parameter pair integral at \(17\) is excluded under the stated Galois premise. There is no requirement that the entire reduced hull be squarefree or have nonzero constant term.

This is a conditional obstruction for real tableaux, not a stage lower bound over characteristic \(17\), and not an exclusion of the separate weighted-zero or repeated-weight cases.

## 1. Why a single residue role is sufficient even at repeated reduction

The genuine rank-four fourth equations give a zero coefficient determinant \(D_4\) on the actual ordered proper role \((a,t,d,e)\). Its clock data consist of only those four roots, together with
\[
 Q_r(x)\coloneqq \frac{\mathcal H(x)}{x-r},\qquad
 v_r\coloneqq \frac{1}{\mathcal JQ_r(1)}
 \tag{1}
\]
at those roots, where \(\mathcal H\) is the monic ordinary weighted hull. Thus omitted roots are needed only through coefficients of \(P\), not through their distinct residue images or their own weight denominators.

At the stated valuation the monic hull has integral coefficients: the fixed leading coefficient of \(L_8\) is a unit at \(17\). Extend the place to its splitting field \(E\) over \(K\). All eight actual roots are integral, and reducing the monic product of their linear factors gives the full reduced hull in the residue field. In particular every distinct residue root has at least one actual lift, even if its multiplicity in the reduced polynomial is greater than one. For any four distinct chosen residue roots, select one actual lift of each; the lifts are distinct because their images are distinct.

The reduced coefficient tuple belongs to \(\mathbb F_{17}^2\). Its reduced hull splits in the corresponding finite extension of \(\mathbb F_{17}\); that extension embeds in the residue field of the extended place since the latter contains all the reduced roots and hence their splitting field over the prime field. Identify the exact finite computation with this field by any such embedding. By the assumed transitivity over \(K\), choose an automorphism of \(E/K\) sending the actual ordered role to the four chosen lifts, and precompose the valuation by it. It preserves the coefficients and their residues, and sends the four actual role roots to the desired residue values. This does not assert any change of real order or physical chronology.

Formula (1) uses polynomial division by a monic linear polynomial, equivalently synthetic division, so specializing \(Q_r\) gives the quotient by one occurrence of the chosen residue root even if that root is repeated in the full reduction. In the checked witness the four selected residue roots are nonzero and distinct, so all fixed Hermite node differences (including those against zero) are units, and (1) has a unit denominator at those four roots. The integer primitive denominators are at most eight here and are units as well. Neither a weight denominator at an omitted root nor a difference of two omitted roots is inverted. Thus if the witness determinant is nonzero, the actual \(D_4=0\) cannot reduce to it. No choice of a residue value for an actual head or actual diagonal is used.

## 2. Exhaustive finite witnesses

The replay checks every \((\bar\lambda,\bar\mu)\in\mathbb F_{17}^2\), all \(289\) coefficient residues. For each it factors the reduced monic hull, takes the finite field of degree the least common multiple of its factor degrees, and checks its complete factorization into linear factors there, with the original multiplicities. It searches only among distinct nonzero residue roots with unit denominators in (1). The computation includes \(15\) full reductions with repeated roots and \(17\) with a root at zero, not necessarily disjoint categories.

For every coefficient pair it finds four such residue nodes with \(P'(d)\) and \(W=\omega(e)\) units for the finite calculations, and a nonzero fourth determinant. Here \(P'(d)\) is the third-diagonal denominator of the fourth proof. The determinant identity in characteristic zero needs no division by \(W\); unit tests here simply let the two arithmetic modes compare a common normalized answer. The standard calculation uses cleared determinants with cardinal derivatives. The direct one builds Hermite coefficient polynomials, computes the two diagonals at the checked finite role, and evaluates the actual fourth residual linear forms. Both modes give the same normalized witness digest. The contradiction in §1 applies to every tested residue pair, proving the stated theorem.

For example, if an actual rational parameter pair in this chart had \(S_8\) over \(\mathbb Q\), its two denominators could not both be prime to \(17\). Nothing here treats places where a parameter is nonintegral, residues outside the prime field, or Galois groups without the required tuple action. No unrestricted stage bound changes.

## Replay

The executable covers the exact extension-field search and its independent coefficient-mode determinant checks. The parent proof supplies the characteristic-zero fourth equations. This is not Lean-native.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
