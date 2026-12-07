# Three fixed receivers exclude a late marker root at a nonfixed neutral four/four host

**Theorem.** Retain the real aligned strict nineteen-stage ordinary ERK12 full-spread \((f_5,f_6)=(5,7)\) late-surplus single-escape chart with \((r,q)=(4,4)\), and assume ordinary neutrality \(BF_6\subset K\), \(B=\operatorname{diag}(b)\). Use the actual complementary cubic and finite-host theorem
\[
 w=Ad,\quad F_6=U+w\mathcal P_3(C),\quad
 F(c)=e_{19}+U_0+wQ(c),\quad F=PQ,\quad
 h\odot(P(c)-w)\in K ,
\]
where \(F=XD_5,\ D_5=132X^5-330X^4+300X^3-120X^2+20X-1\). Suppose the one-dimensional \(K\) is supported at a **nonfixed** forward clock \(\kappa\), so \(Q(\kappa)\ne0,\ P(\kappa)\ne0\) and the finite-host theorem gives
\[
                  2P(\kappa)-(1-\kappa)P'(\kappa)=0.
\]
Then the marker cubic necessarily satisfies \(Q(0)=0\). Its two positive interior roots are the first two distinct positive fixed-score clocks in physical order. No positivity of individual coefficients at the nonfixed host is assumed.

The proof explicitly accounts for the extra grade-seven pure direction at the actual late rank \(f_7=10\); the protected rank-nine proof cannot simply be substituted. This is a chronology restriction, not an exclusion of the entire nonfixed neutral branch or a new unrestricted stage floor. The unrestricted real interval remains 19–20.

## 1. The exact additional grade-seven pure direction

Use grade equal to rooted size minus one. By the [forced seventh theorem](../erk12-nineteen-late-surplus-four-adjoint-forced-seventh/README.md),
\[
 \operatorname{Ann} E_7=h\mathcal P_2(C),\quad f_7=10,\qquad
 \dim(F_6+CF_6)=8.
\]
The [fixed host theorem](../erk12-nineteen-late-surplus-four-four-finite-host/README.md) gives exact \(Bw=0\), \(T=0\) under neutrality; it also gives independence of \(h^\kappa\) from \(K\). All localizations are on the full original fibres.

Let \(z=P(c)-w\). The true marker gives \(Q(c)z=e_{19}+U_0\), so \(z^\kappa\in U\) at this nonfixed host. Since \(BU\subset K\) and \(Bw=0\), the row \(P(\kappa)b^\kappa=Bz^\kappa\) is in \(K\). There is an actual nonzero weighted score at the host in its measured reverse inlet; \(p=1-\kappa\ne0\). Thus \(b^\kappa\) is a nonzero generator of \(K\). It is a zero pooled ordinary row because it kills the constant, but is not individually zero.

The independence of \(h^\kappa\) and \(b^\kappa\) allows an original column \(\eta\), supported just on the \(\kappa\)-fibre, with
\[
                         h\eta=0,\qquad b\eta=1.
\]
Then \(hC^j\eta=0\) for \(j=0,1,2\), so the actual numerical equality for \(E_7\) puts \(\eta\in E_7\). In particular it is the numerical value of a genuine grade-seven formal combination of rooted profiles. Its scalar model has degree at most seven, zero origin value (the literal origin is not \(\kappa\)), and moments
\[
                   \int_0^1 X^j R(X)\,dX=\kappa^j,\qquad 0\le j\le4.
\]
These are real actual order costs \(7+j\le 11\). Choose its representative model to be the unique degree-five-or-lower polynomial \(R_\kappa\) of zero constant term with those five moments. Explicitly, with \(H_{ij}=1/(i+j+2)\), \(0\le i,j\le4\),
\[
 R_\kappa(X)
 =X\, (1,X,\ldots,X^4)\,H^{-1}(1,\kappa,\ldots,\kappa^4)^{\mathsf T}.
\]
The matrix is positive definite by the Gram for \(X\,dX\); its inverse is given in the exact checker.

Why is this representative genuine? The [scalar-alias ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade) identifies exactly the grade-seven aliases as the scalar polynomials of degree at most seven with zero origin value and the five zero moments through degree four. The difference of the original model of \(\eta\) and \(R_\kappa\) meets those conditions, hence is a genuine alias of zero full numerical value. Subtracting such an alias fixes the model without changing \(\eta\). Therefore
\[
                       \xi=\eta-R_\kappa(c)\in F_7 .
\]
The line \(K\) kills \(R_\kappa(c)\), and its generator \(b^\kappa\) has nonzero read on \(\eta\). Thus \(\xi\) is independent of \(F_6+CF_6\) and of the genuine terminal pure \(JF(c)\), where \(J\) denotes primitive from zero. Also \(JF(c)_{19}=1/42\) while \(F_6+CF_6\) is terminal-zero. The known dimension ten gives the **actual** pure room
\[
                   F_7=(F_6+CF_6)+\mathbb R\,JF(c)+\mathbb R\,\xi .
\]
In particular, on every honest fixed score at forward clock \(x\), away from the nonfixed host, every genuine grade-seven pure read has the form
\[
                           \lambda\, JF(x)-\mu\,R_\kappa(x)
\]
with the same two scalar coefficients over all those scores. This is not a claim that the additional pure direction is supported on the host: its scalar correction is essential.

## 2. Every offhost Q-root has an exact pre-failure primitive test

All seven fixed Lobatto fibres lie away from the nonfixed \(K\)-clock. Their positive pooled ordinary weights are genuine by the complementary Cauchy identity \(B_{\rm ord}=B_{\rm Lob}\) at \(T=0\). Pointwise neutrality offhost makes any scored coordinate honest, meaning zero on the entire actual \(F_6\). Every fixed fibre has a score, and its local \(\langle1,U,w\rangle\) feature room is full because its localized \(K\) is zero. Two honest peers would have identical features, so there is exactly one honest coordinate there, carrying the whole positive ordinary pool. On the other (raw) coordinates the local pure feature room fills all raw coordinates, by its zero honest read and the additional rank-one constant contribution. The actual first constant-match failure is therefore precisely that unique honest coordinate.

At a fixed \(Q\)-root \(a\), \(P(a)\ne0\). Since \(h\odot z\in K\), the offhost original product is zero individually. The honest score has \(w=0\), hence \(h=0\) there. Moreover \(z\) restricted to the entire raw complement is matched by a localized \(U\)-vector. To see this, if \(w^a\in U^a\), the raw room is already \(U^a\). Otherwise \(w^a\) is effective, \(hw^a\ne0\) by the [fixed host theorem](../erk12-nineteen-late-surplus-four-four-finite-host/README.md), and the kernel of \(h\) on the raw room \(U^a+\mathbb Rw^a\) is exactly \(U^a\). Because the honest h-read is zero and the product \(h\odot z\) vanishes, the raw part of \(z\) belongs to this kernel. In either case the whole raw match follows, not just a match up to the first score.

Take \(a\) a positive \(Q\)-root and \(f=Q/(X-a)\) of degree two. The actual grade-five input \(z f(c)\) has scalar model \(P f=F/(X-a)\). At all other Q-fibres its values vanish. On every off-Q, nonterminal fibre its values are \(U_0/(c-a)\) by the exact marker, including the nonfixed host. At \(a\) its raw values match by invariant \(U^a\) as just proved. Therefore a single true \(U\)-correction removes all these coordinates, and leaves an actual grade-six input with model \(F/(X-a)\), supported only on the honest \(a\)-coordinate and possibly the literal terminal. This uses genuine grade six for the global invariant correction, not a claimed lower grade.

By strictness its advance vanishes at all physical indices up to and including the honest \(a\)-score. If there are two earlier distinct positive fixed-score clocks \(e,f_*\) (necessarily interiors, since the literal unit is last), that advance vanishes at all three honest scores \(e,f_*,a\). Its discrepancy from the model \(I_a=J[F/(X-a)]\) is an actual grade-seven pure. By §1, at the three nodes there exist common real \(\lambda,\mu\) with
\[
               I_a(x)+\lambda JF(x)-\mu R_\kappa(x)=0,
                                      \qquad x=e,f_*,a.
\]
Hence the three-by-three determinant with columns \(I_a,JF,R_\kappa\) on these three nodes must vanish. Crucially, this determinant uses the additional grade-seven correction and has three conditions, rather than the two-condition protected rank-nine proof.

## 3. Exact characteristic-zero determinant exclusion

Scale the fixed \(F\) to be monic; the first two determinant columns scale by the same nonzero factor, so zero/nonzero is unchanged. The candidate polynomial \(P\) can likewise be monic. For each three-element subset \(P\) of the six fixed roots and complementary \(Q\), take each positive \(a\in Q\) and each unordered pair of distinct remaining proper interiors \(\{e,f_*\}\). These are all 300 possible fixed triples (the order of the two earlier nodes changes only a sign). The determinant
\[
                 D(\kappa)=
 \det\begin{pmatrix}
  I_a(e)&JF(e)&R_\kappa(e)\\
  I_a(f_*)&JF(f_*)&R_\kappa(f_*)\\
  I_a(a)&JF(a)&R_\kappa(a)
 \end{pmatrix}
\]
has degree at most four in \(\kappa\), with coefficients in the splitting field of the five proper nodes. We need its coprimality with \(G_P(X)=2P(X)-(1-X)P'(X)\), a cubic with leading coefficient five.

Use the prime \(787\). The five distinct roots of the fixed quintic reduce to \(21,253,394,535,767\); the origin adds 0. The leader 132 and the denominators of all integrals (at most seven), and the leader five of \(G_P\), are units. \(H^{-1}\) has the exact integer entries in the checker. At a place above 787 in the splitting field, all the fixed roots are integral and reduce distinctly to these six labels. Any stationary \(\kappa\) satisfying \(G_P(\kappa)=0\) is also integral at an extension of that place, because \(G_P/5\) is monic with integral coefficients.

The exact checker evaluates the three-by-three determinant coefficient polynomials and then the determinant of multiplication by \(D\) in the three-dimensional quotient by \(G_P\) modulo 787. All 300 determinants are nonzero; their product modulo 787 is 644. A separate Euclidean gcd implementation also found all 300 gcds equal to one. Nonzero quotient determinant means \(D\) is a unit modulo the reduced \(G_P\), hence the two cannot have a common root after any residue extension. An actual characteristic-zero common root, integral as above, would reduce to such a root. This excludes every fixed triple and every one of the three real stationary host candidates without selecting a numerical algebraic embedding.

Thus no positive Q-score \(a\) can follow two earlier distinct positive fixed-score clocks. Every positive Q-root must lie among the first two such clocks. If \(Q(0)\ne0\), all three of its roots are positive fixed interiors, impossible. Hence \(Q(0)=0\), and its other two roots are the first two positive fixed-score clocks. No stage count changes.

The arithmetic replay is standalone standard-library exact Python, no external symbolic solver. This is a written mathematical result; no native Lean claim.
