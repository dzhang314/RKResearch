# A rational split-moment obstruction and positive sparse RK bounds

Status: independently audited mathematical proof and exact modular replay passed. No Lean compilation. This establishes a coefficient-domain distinction for positive-output sparse Runge–Kutta methods. The internal entries need not be nonnegative for the upper bound.

**Theorem (rational quadrature).** Let \(h\ge2\) be a power of two and let \(h\le k<3h\). There is no quadrature with at most \(k\) rational nodes, of any signed rational weights, that is exact for the uniform moments on \([0,1]\) through degree
\[
                           d=k+h-1.
\tag{1}
\]
The nodes are not assumed to lie in the interval. The obstruction is entirely modulo four.

**Consequence (RK over \(\mathbb Q\)).** For an ERK with at most \(k\) nonzero entries per row and \(\mathbf b\ge0\), the order is at most \(2(k+h)\). One may choose the smallest power of two \(h\ge2\) for which \(k<3h\); for every \(k\ge2\) this choice also satisfies \(h\le k\). For varying-diagonal DIRK or strict SDIRK the same assertion applies with \(k+1\) in place of \(k\) when \(k\) counts only strict predecessors.

Together with the rational positive Jacobi-mixture constructions, the exact ERK order ceilings for four and five strict predecessors are therefore twelve and fourteen, respectively, even in the larger class allowing signed internal entries and nonnegative output weights. The real-closed-field ceiling for four strict predecessors with all coefficients nonnegative is thirteen by the separate real upper/lower results. A rational tableau at that order is impossible.

## 1. The moment equations imply a middle-block relation modulo four

Suppose a quadrature as in the first theorem exists. Its node polynomial may be padded with arbitrary rational roots, including repetitions, to degree \(k\). Clear each linear factor separately to a primitive integer factor, obtaining
\[
           P(X)=\prod_{i=1}^{k}(B_i X-A_i)
                 =\sum_{j=0}^k C_j X^j ,
\tag{2}
\]
with \(\gcd(A_i,B_i)=1\) and \(B_i\ne0\). It vanishes at every quadrature node. Exactness through degree \(d\) gives
\[
                     I(X^rP)=0,\qquad 0\le r<h,
\tag{3}
\]
where \(I(X^j)=1/(j+1)\).

Let \(L=\operatorname{lcm}(1,2,\ldots,d+1)\), and put \(C_j=0\) outside \(0\le j\le k\). Since \(2h\le d+1=k+h<4h\), the largest power of two dividing \(L\) is \(2h\). Among the denominators from one to \(d+1\), only \(h,2h,3h\) can produce nonzero coefficients modulo four in \(L I(X^rP)\); if \(3h>d+1\), the corresponding coefficient is simply outside the polynomial degree and contributes zero. The coefficient for \(2h\) is odd, and those for \(h\) and \(3h\) are two modulo four. Multiplying by the inverse of the odd coefficient and reindexing \(j=h-1-r\) gives
\[
                     C_{h+j}\equiv2(C_j+C_{2h+j})
                            \pmod4,\qquad 0\le j<h.
\tag{4}
\]

Write the coefficient blocks of length \(h\) as
\[
                P=L_0+X^h M+X^{2h}H_0
                       \quad(\deg L_0,\deg M,\deg H_0<h).
\]
Their relation is \(M=2(L_0+H_0)\) modulo four. In particular the entire middle block vanishes modulo two.

## 2. Classification of the split polynomial modulo two

Each primitive factor in (2) is nonzero modulo two and is, up to its only nonzero scalar, one of \(1,X,X+1\). Write
\[
                    \overline P=X^u(X+1)^v,\qquad u+v\le k<3h.
\tag{5}
\]
Write \(u=ah+u_0\) and \(v=bh+v_0\), with \(0\le u_0,v_0<h\) and \(a+b\le2\). Put \(R=X^{u_0}(X+1)^{v_0}\). Since \(h\) is a power of two, the Frobenius identity in \(\mathbb F_2[X]\) gives
\[
                    \overline P=X^{ah}(1+X^h)^b R .
\]

The vanishing middle block leaves only three possibilities:
1. \(u+v<h\), so all nonzero coefficients lie in the low block.
2. \(u\ge2h\), so all nonzero coefficients lie in the high block.
3. \(v\ge2h\), so the low and high blocks are equal, namely \(R\) of degree \(<h\).

For clarity, here is the exclusion of the other exponent choices. If \(a=b=0\), the degree of \(R\) is less than \(2h\), so the zero middle block forces \(\deg R<h\). If \(a=1,b=0\), its first nonzero monomial lies at degree \(h+u_0\), inside the forbidden block. If \(a=0,b=1\), split \(R=L+X^h H\) with low-degree blocks. The middle block of \((1+X^h)R\) is \(L+H\), so vanishing would give \(R=(1+X^h)L\), divisible by \((X+1)^h\), contrary to \(v_0<h\). If \(a=b=1\), the remaining degree is \(<h\) and the middle block is the nonzero \(R\). Finally \(a=2,b=0\) or \(a=0,b=2\) gives respectively possibilities 2 and 3, again with \(\deg R<h\).

## 3. The three possibilities cannot satisfy the modulo-four relation

Normalize each primitive factor modulo four by an odd unit. It becomes one of
\[
       X+2\alpha,\qquad X+1+2\beta,\qquad 1+2\gamma X
                \qquad(\alpha,\beta,\gamma\in\{0,1\}).
\]
Such normalization multiplies \(P\) by an odd unit and preserves (4). On multiplying the factors, products involving two corrections vanish modulo four. Consequently
\[
\begin{split}
 P\equiv{}&X^u(X+1)^v
       +2A X^{u-1}(X+1)^v\\
       &+2B X^u(X+1)^{v-1}
       +2D X^{u+1}(X+1)^v \pmod4 ,
\end{split}
\tag{6}
\]
where \(A,B,D\) are the parity sums of the corrections in the three factor types. A term with an absent type is absent (in particular \(D=0\) when there are no constant-type factors). The three corrections can be calculated modulo two before multiplication by two.

In possibility 1, the uncorrected product has degree \(u+v<h\). The only possible middle-block contribution in (6) is at \(X^h\), from the last term when \(u+v=h-1\). The high block is zero. But (4) requires \(M/2\), modulo two, to equal the nonzero low-block polynomial \(X^u(X+1)^v\). If \(u+v<h-1\), there is no middle contribution. If \(u+v=h-1\), the low-block polynomial has degree \(h-1\ge1\) and so cannot be matched by a correction supported only at the constant coordinate of the middle block. Both alternatives are impossible.

In possibility 2, \(u\ge2h\). The uncorrected product starts at degree at least \(2h\); the only possible middle contribution in (6) is the monomial at \(2h-1\) from the first correction when \(u=2h\). There is no low block. If \(u>2h\), there is no middle contribution, whereas the high block is nonzero modulo two. If \(u=2h\), the high block has nonzero constant coefficient, while the possible middle contribution corresponds to its coordinate \(h-1\ge1\). Again (4) is impossible.

In possibility 3, \(v=2h+v_0\) and \(r=u+v_0<h\). Now use the exact identity
\[
                    (1+X)^{2h}\equiv1+2X^h+X^{2h}\pmod4 .
\tag{7}
\]
For \(h=2\) this is the binomial formula; in general it follows inductively by squaring, since the cross terms with \(2X^h\) are divisible by four and the remaining cross term is \(2X^{2h}\). Put \(R=X^u(X+1)^{v_0}\). The uncorrected low and high blocks are \(R\), and the middle one is \(2R\). Thus the right side of (4) is zero modulo four regardless of the corrections, since the low and high blocks remain equal modulo two.

The first correction in (6) has no middle contribution (its prefactor degree is lowered by one and its shifted high component starts at or above \(2h\)). The last correction has none either: if \(r<h-1\), its low factor has degree below \(h\); if \(r=h-1\), the number of nonconstant factors is \(2h+r=3h-1\), which exhausts all \(k<3h\) factors, so \(D=0\).

If \(v_0>0\), the second correction has no middle contribution for the same degree reason, by factoring \((1+X)^{2h}\) modulo two. Then the middle block is \(2R\ne0\). If \(v_0=0\), use
\((1+X)^{2h-1}=1+X+\cdots+X^{2h-1}\) modulo two. Multiplying it by \(X^u\), with \(0\le u<h\), places a one at every middle-block coordinate. Hence the middle block divided by two is, modulo two,
\[
                     X^u+B(1+X+\cdots+X^{h-1}).
\]
It is either a nonzero monomial or the sum of all \(h\) monomials except one, and is nonzero since \(h\ge2\). This is the last contradiction to (4).

We have proved the rational quadrature theorem. In fact the same congruence proof works over any field with a discrete valuation having uniformizer two and residue field \(\mathbb F_2\): clear each linear factor into its valuation ring with at least one unit coefficient, whose residues modulo four are exactly those used in (6). No assertion about all ordered fields follows from this arithmetic obstruction.

## 4. Application to nonnegative-output RK

Let the tableau have order \(p\), with \(b_i\ge0\). The usual primitive stage defects
\[
           \mathbf q_j=jA\mathbf c^{\odot(j-1)}
                                 -\mathbf c^{\odot j}
\]
satisfy \(\mathbf b^T\mathbf q_j^{\odot2}=0\) for \(2j+1\le p\). This follows by expanding the three rooted-sum weights of the square at grade \(2j\). Since the coefficient field is ordered, the defect vanishes at every stage with \(b_i>0\). The order-two condition \(\mathbf b^T\mathbf c=1/2\) ensures at least one such stage has \(c_i\ne0\). For this row the normalized quadrature with weights \(a_{ij}/c_i\) and nodes \(c_j/c_i\) is exactly uniform through degree \(\lfloor(p-1)/2\rfloor-1\). The weights may be signed and the nodes need not lie in \([0,1]\); neither possibility avoids the rational obstruction.

For a rational ERK with row cap \(k\), if \(p\ge2(k+h)+1\), this normalized quadrature is exact through degree at least \(k+h-1\) with at most \(k\) rational nodes, forbidden by (1). Thus \(p\le2(k+h)\). A lower-triangular implicit row with at most \(k\) strict predecessors has at most \(k+1\) total nodes, including the possible diagonal node at one, so apply the same result with \(k+1\).

For \(k=4\) and \(5\) choose \(h=2\). The upper bounds are twelve and fourteen. The rational Jacobi construction realizes each of these orders with all physical coefficients nonnegative, hence makes the bounds sharp even without an internal sign restriction on the upper-bound side. For larger caps this is a general arithmetic upper bound, not a matching existence claim.

## 5. Exact modular replay

The dependency-free accompanying verifier independently enumerates multisets of the six normalized primitive linear factors modulo four for every \(h\le k<3h\) at \(h=2,4,8\) (including \(k=2,\ldots,23\)). It multiplies each multiset polynomial and tests the original integral congruences after denominator clearing, not only the abstract block relation. All 486,051 multiset checks exclude the moment identities; the program additionally checks equivalence of the original congruence matrix and block formula. This finite replay is a check on the all-order proof, not the justification for extending beyond the enumerated sizes. Independent peer review passed the full proof, including the field-valuation extension and the signed-inner-coefficient RK transfer.
