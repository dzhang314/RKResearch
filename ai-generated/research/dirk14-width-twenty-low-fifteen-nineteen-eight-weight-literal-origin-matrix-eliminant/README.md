# Explicit matrix norms for the two remaining regular parameter branches

Under the hypotheses of the [eight-weight literal-origin finite-spectrum theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md), this note gives explicit unexpanded necessary polynomials for the **regular no-completion and variable masked-completion branches**. Together with the three products in the [degree-bound note](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-spectrum-degree/README.md), these give a finite matrix formula for a nonzero necessary polynomial covering all five branches. This is not the assertion that the roots of those polynomials are feasible, nor that they belong to the separate comparison locus.

## 1. Fix the polynomial inputs

Use five ordered distinct nonzero roles \(\boldsymbol r=(a_1,a_2,a_3,d,e)\) from the seven roots of \(W_\theta=J_7+\theta J_6\), and let \(G\) be their product times all their pairwise differences as in the degree-bound note. In either branch use exactly its compact normalized system: \(L=1\), \(H=\mathcal J\phi(d)-IF\) substituted for the fourth head, \(R_4=R_5=0\), and the indicated two uncompleted fifth eliminants or the indicated masked-completion eliminants. No mask clock or fifth head is a variable. Write
\[
 L=\frac{p_1h_1+p_2h_2+p_3h_3}{G^3}.
\tag{1}
\]
The \(p_i\) are polynomials in the role nodes. This fixed clearing exists by the Hermite basis formulas. The only first-head pivot used below is \(p_1\). On its nonzero chart substitute
\[
 (h_1,h_2,h_3)
       =\left(\frac{G^3-p_2 X-p_3 Y}{p_1},X,Y\right).
\tag{2}
\]
For each remaining equation, first clear its power of \(G\) using the table in the degree-bound note, then multiply the substituted expression by \(p_1^h\), where \(h\) is that row's head-degree bound in that table. Denote the resulting polynomials in \(X,Y\) by \(f_1,\ldots,f_k\), putting \(R_4\) first. Their coefficients are polynomials in the five role roots. Their total degrees in \(X,Y\) are at most \(D=11\) for no completion and \(D=15\) for masked completion, and \(f_1\) has degree at most three. Exact row equations for each of these two lists, including clearing degrees for every masked minor, are in the pinned compact systems. A true point with \(p_1G\ne0\) solves this cleared list. Pivot failure will be included as an explicit factor of the final polynomial.

Work for the moment over the function field of the generic role. The compact systems have empty generic geometric fiber by the checked Gauss-place argument in the degree-bound note; \(R_4\) is not identically zero on the \(L=1\) plane, as the full fixed-completion quadratic certifies. The pivot is generically nonzero. Indeed at the Gaussian specialization some coefficient of \(L\) is nonzero, and permuting the first three roles permutes these coefficients; the necessary generic root transitivity is proved in §3. Thus the \(f_i\) have no common geometric zero in the affine head plane, and \(f_1\ne0\).

## 2. A fixed Macaulay truncation suffices

The following elementary bound avoids choosing a degree from a potentially degenerate specialization. Let \(K\) be a characteristic-zero field, let \(f_1,\ldots,f_k\in K[X,Y]\) have total degrees at most \(D\ge3\), with \(0\ne f_1\) of degree at most three, and suppose they have no common zero over an algebraic closure. Then \(1\) belongs to the \(K\)-span of their monomial multiples with multiplier degree at most
\[
                             B\coloneqq 10D-2.
\tag{3}
\]
The coefficients and degrees in the following argument are only generic ones; there is no claim that the same representation has integral coefficients or that any leading coefficient remains a unit at a special parameter.

If a nonzero constant occurs the result is immediate. Otherwise take \(f=f_1\) and a constant linear combination \(g\) of the other generators coprime to \(f\). Each irreducible factor of \(f\) over the algebraic closure fails to divide at least one of the other generators, since a nonconstant common factor would have a geometric zero. There are finitely many factors and thus finitely many proper linear conditions to avoid when choosing the coefficients of \(g\). Also choose \(g\) to retain the largest degree of the other nonzero generators, by avoiding cancellation of their leading forms. If \(g\) is a nonzero constant, the conclusion again follows. Put \(m=\deg f\le3,\ n=\deg g\le D\). By an invertible linear change of the two variables assume that the degree in each separate variable of each of \(f,g\) equals its total degree. Choose its two axis directions off the zeros of the leading homogeneous terms. Both changes and their inverses preserve total degree. The two univariate Sylvester resultants \(R_X(X),R_Y(Y)\) are nonzero by coprimality; scale them to be monic over \(K\).

Here are the required degree bounds on the resultant identities. For the \(Y\)-resultant, the rows of the Sylvester matrix are the coefficient rows of \(Y^j f\), \(0\le j<n\), and \(Y^j g\), \(0\le j<m\), in ascending \(Y\)-degree. A row has weight \(m+j\) or \(n+j\); a column for \(Y^l\) has weight \(l\). The degree in \(X\) of an entry is bounded by the row weight minus the column weight. The difference of all row and column weights is \(mn\), so \(\deg R_X\le mn\). In the cofactor identity for the constant column the multiplier of a row of weight \(w\) has degree in \(X\) at most \(mn-w\). Thus \(R_X=U_Xf+V_Xg\) with the degree of each product at most \(mn\). The same argument proves the corresponding identity for \(R_Y\). If either resultant is constant, this already proves (3).

Otherwise reduce multipliers in an identity \(\sum q_i f_i=1\) modulo the two monic univariates. The identity exists over \(K\) by the Nullstellensatz and extension of fields. It follows that there are \(q_i'\) of bidegrees less than \((\deg R_X,\deg R_Y)\) for which
\[
                 1-\sum_i q_i'f_i=u R_X+v R_Y .
\tag{4}
\]
The total degree on the left is at most \(2(mn-1)+D\). Division by the monic univariate in \(X\), then the one in \(Y\), gives (4) without increasing that bound. Inserting their cofactor identities costs at most a further \(mn\) in the bound on each product; expanding \(g\) in the original generators does not increase it. The resulting bound is \(3mn+D-2\le B\). Substituting back after the linear change also preserves the bound. This proves (3), including every possible generic degree loss; only a nonzero polynomial of degree at most three was needed as the first equation.

Use the following matrix with this fixed \(B\). Its **rows** are the coefficient rows of \(X^iY^j f_\alpha\), for each \(\alpha\) and \(i+j\le B\). Its **columns** are all monomials through degree \(B+D\), in a fixed order with the constant first. Denote it by \(\mathcal M_D(\boldsymbol r)\), and let \(e_0\) be the constant coefficient row. Thus \(e_0\) belongs to its row span on the generic role by (3). The choices \(D=11,15\) use \(B=108,148\), respectively. All entries are polynomial in the role nodes; neither the Sylvester multipliers used to prove (3) nor their denominators enter this matrix.

## 3. Generic rank and its upper bound at specialization

The generic splitting-field group over \(\mathbb Q(T)\), where \(T\) is indeterminate, is \(S_7\). To see this, let \(K_0\subset\mathbb R\) be the real splitting field of the fixed Radau polynomial \(J_7\). Its group is \(S_7\) by the [factor checks and transposition argument](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-radau-complete/README.md). Since the seven Radau roots are simple, lift each uniquely to a root of \(J_7+TJ_6\) in \(K_0[[T]]\), using successive coefficients and the nonzero derivative at its constant term. Every automorphism of \(K_0/\mathbb Q\) acts coefficientwise and permutes these lifts just as it permutes their constant terms. It restricts faithfully to the field generated by the lifts over \(\mathbb Q(T)\). This embeds \(S_7\) in the generic group, which is itself a subgroup of \(S_7\).

In particular all ordered five-root roles are conjugate. This also justifies the nonzero first pivot used in §1: if the first coefficient were identically zero under one generic role, conjugating and relabeling would make all three first-three coefficients identically zero, in contradiction to the checked Gaussian specialization. The generic rank \(r_D\) of \(\mathcal M_D\) is the same for all roles by conjugacy, and the generic augmented rank of the matrix with row \(e_0\) appended is still \(r_D\).

For any actual real parameter and any of its ordered distinct role tuple, evaluate the resulting polynomial matrix. Its augmented rank is at most \(r_D\), since all \((r_D+1)\)-minors of the augmented matrix vanish identically on every generic role. One direct specialization argument avoids any exceptional denominator: lift each actual simple real root to a power series in \(u\) with parameter \(\theta+u\), using the same formal root construction over \(\mathbb R\). The field generated by these seven series is a splitting field of the generic hull over the embedded \(\mathbb Q(T)\), \(T\mapsto\theta+u\); their ordering gives a generic role, so each indicated determinant vanishes on them. Taking constant terms proves the same vanishing at the actual roots. This uses polynomial entries already cleared in (2), not rational functions that may have poles.

If the actual parameter supplies a solution of the cleared head system, the column of monomial values at that solution is killed by every row of \(\mathcal M_D\) and has \(e_0\)-value one. Thus \(e_0\) is not in the actual row span. Its augmented rank is strictly greater than its unaugmented rank, which consequently is less than \(r_D\).

## 4. The explicit product formula

For either fixed \(D,B\), make the following finite polynomial expression:
\[
 \mathcal N_D(T,s)\coloneqq
  \prod_{\boldsymbol r\text{ ordered distinct role}}
   p_1(\boldsymbol r)\,
   \det\!\left(I+s\,\mathcal M_D(\boldsymbol r)^{\mathsf T}
                            \mathcal M_D(\boldsymbol r)\right),
 \qquad
 \Delta_D(T)\coloneqq\operatorname{lc}_s\mathcal N_D(T,s).
\tag{5}
\]
The product runs over all \(7\cdot6\cdot5\cdot4\cdot3\) ordered roles in the roots of the generic hull. It is a symmetric polynomial in those seven roots, hence a polynomial over \(\mathbb Q\) in \(T,s\). Taking its leading coefficient in \(s\) is a finite polynomial operation, with no matrix of unknown size and no ideal contraction. In particular no generic rank needs to be supplied as external input to (5).

In the Radau formal embedding the coefficient of \(s^j\) in the determinant in (5) is the sum of squares of all \(j\)-minors by Cauchy–Binet. A nonzero sum of squares cannot cancel: among nonzero squares the lowest leading exponent is even and its coefficients are positive. Thus every determinant factor has generic degree \(r_D\) in \(s\), and the leading coefficient of the product is precisely the product of the guards \(p_1\) and the sums of squares of \(r_D\)-minors. This real embedding argument is only a proof of generic noncancellation, not a real-positivity test on actual tableau entries.

Thus \(\Delta_D\in\mathbb Q[T]\) is nonzero. If an actual solution has \(p_1=0\) in its role, the guard in (5) vanishes. Otherwise its cleared head point makes the rank fall as in §3 and all \(r_D\)-minors vanish, so the corresponding leading-coefficient factor in (5) is zero. This argument handles specializations where coefficient degrees drop or a chosen leading term at the Sylvester stage vanishes: no evaluated Sylvester multiplier or pivot other than the stated factored guard is used.

Multiplying the two polynomials (5) by the three explicit branch products supplies the promised algebraic expression. It is a necessary, possibly much larger and less sharp polynomial than the squarefree degree construction. No expanded coefficients, root classification, Lean certificate, or unrestricted stage-bound increase is claimed.

## Replay

This is a symbolic construction; the replay verifies the pinned finite-spectrum, degree and Radau prerequisites. No large matrix is expanded in the replay.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
