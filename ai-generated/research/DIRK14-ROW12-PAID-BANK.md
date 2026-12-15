# The nine-site obstruction at a critical one-dead receiver

**Independently audited written argument.** Keep the real ordinary
width-20 DIRK14 hypotheses, with exactly one zero output weight \(b_j\),
first later receiver \(h=12\), and \(e_j\notin F_6^+\).
The published stage-twelve theorem does not exclude this cell. It does
force a small exact bank on the nine-site tail \(S=12{:}20\).
In particular the restricted reflected sixth and seventh pure ranks
are five and seven, the supported grade-six forward space is a line
starting exactly at row twelve, and a prefix interpolation witness
exists in grade six but **not** in grade five. No clock inventory,
placement, or sign of an individual weight is assumed. All assertions
refer to actual grade spaces, not fitted numerical ones.

Use the [stage-twelve receiver theorem](DIRK14-FIRST-RECEIVER-BOUND.md) and the tight seams:
\((F_6^-)^\perp=E_7^+\), \((E_6^+)^\perp\cap e_{20}^\perp=F_7^-\);
\(F_6^\pm,F_7^\pm\) have dimensions five and seven.
With \(B=\operatorname{diag}b\), the weight-mask map gives
\(BF_6^+=F_6^-\), hence \(e_j\perp E_6^-\).
The column \(z=Ae_j-a_{jj}e_j\) starts at twelve and kills
\(E_5^-\). Both total and pure ranks on a suffix grow as in the
stage-twelve proof; in particular the restricted pure ranks increase
strictly from grades two through six, since the suffix is larger than
the bound five on the sixth pure rank.

## A pure witness can push a receiver later

A witness of grade \(d\) is a column \(U_d\in E_d^+\) equal to
\(e_j\) through row twelve. The published interpolation argument gives
a grade-six witness. Choose a witness of *least* grade \(d\le6\).
It has nonzero model. Here is the reason that also handles the
eight-site suffix, where total sixth rank need not be full.

If the least witness were pure, \(d\ge1\) and the absence of a
grade-\((d-1)\) witness would give interpolation from the other rows
through twelve, with \(v=r-e_j\) killing \(E_{d-1}^+\). Put
\[
 D=(A-a_{jj}I)U_d,\qquad A'=A+Dv^{\mathsf T}.
\]
The column \(D\) is zero before row twelve, including at \(j\),
and \(D_{12}=a_{12,j}\). Thus \(A'\) is lower triangular
(including row \(j\)), with unchanged clocks. Its column \(j\)
is \(a_{jj}e_j+(A-a_{jj}I)(e_j-U_d)\), which has no later
tap through row twelve.

This edit preserves ordinary rooted order. Expand in marked edges
as in the deletion proof. The row \(v\) kills rooted profiles
through grade \(d-1\le5\), so every bottommost marked child in
a possibly surviving term has grade at least \(d\). At each topmost
mark, expand \(D\) as \(AU_d-a_{jj}U_d\). The first term inserts
the grade-\(d\) rooted pure combination below the marked edge;
the second inserts the same combination as a pointwise factor at
its parent. Both replacements cost at most the original branch grade
and have zero model. If several marks meet at the same parent,
multiply their inserted profiles using rooted products. The scalar
contraction below a topmost mark is just a coefficient of this
replacement. Thus all changed terms are paid and vanish. Either
delete the unreferenced dead stage or apply the published first
receiver cutoff to \(A'\). Both contradict the new chronology.
This proves that the minimum-grade witness has nonzero model.

## The two transfers force the full tail sixth pure rank

Use that witness as \(U\), with model \(G\ne0\), and put
\(w=U-e_j\), \(V=AU-a_{jj}e_j\).
Then \(w,Cw,V,e_{20}\) are supported on \(S\) in \(E_7^+\)
and \(V_{12}=z_{12}\ne0\), \(w_{12}=0\). The previous proof's
two transfers through test degree seven give
\[
 \int G Q=\sum_\theta m_\theta Q(\theta),\quad
 \sum_{i\in S} b_i V_i Q'(c_i)
   =\sum_\theta m_\theta (Q(1)-Q(\theta)),\quad
 m_\theta=\sum_{i\in S:c_i=\theta}b_iw_i .
\]
The omitted integrals are on \([0,1]\). Some nonterminal
\(m_\theta\) is nonzero by the test \((1-x)G\).
Hermite interpolation now requires at least five **effective labels**
in the union of the nonzero weighted pools of \(w,V,e_{20}\).
Specifically at four or fewer labels, including one, prescribe zero
derivatives and value one at a nonterminal label of nonzero \(m\),
zero at all others. This does not count individual nonzero entries
when their pools cancel.

Set \(H=F_6^-|_S\), \(W=H^\perp\), and let \(q_i,r_i\) be the
restricted pure and total reflected ranks. If \(q_6=4\), the
line of global sixth pures supported before \(S\) has at least two
independent members after its clock and primitive advances.
All three columns vanish at \(j\), by the first-receiver
chronology; otherwise a common invariant line annihilating the forward
constant would annihilate the full \(E_{11}^+\). If \(H\) were not
clock-invariant, these two earlier directions together with at least
five independent restrictions of \(F_6^-+CF_6^-\) would exhaust
\(F_7^-\) with rows vanishing at \(j\). That would put \(e_j\)
in \((E_7^-)^\perp=F_6^+\), contrary to the hypothesis.

Thus at \(q_6=4\) the five-dimensional \(W\) is clock invariant.
It splits into pieces on exactly the five effective labels just
counted. Each piece is one-dimensional and has nonzero weighted
mass, by that same count. In the formal polynomial room
\[
 T_i=\{P\in\mathcal P_i:(BP(1-c))|_S\in F_i^-|_S\}
\]
this means \(T_6\) is precisely the polynomials vanishing at
their five reflected labels, one of which is zero. Strict pure
growth gives \(q_5=3\) and \(z\perp E_5^-\) gives \(r_5\le8\).
Rank-nullity gives \(\dim T_5=6+q_5-r_5\ge1\).
Any nonzero member of \(T_5\) is their degree-five nodal polynomial.
Its primitive from zero also belongs to \(T_6\), by the actual
reflected primitive discrepancy and restriction preserving chronology.
But the polynomial has fixed nonzero sign between zero and the
nearest nonzero root on its side, so the primitive does not vanish
at that root. This excludes \(q_6=4\).

## Exactly one supported grade-six line

Now \(q_6=5\) and \(\dim W=4\). The same five-label argument
shows \(H\) is not clock-invariant. Globally \(F_6^-+CF_6^-\)
has dimension at most six since all its elements vanish at \(j\)
and a seventh pure does not. Thus \(\dim(H+CH)=6\) exactly.
By diagonal transposition, the space
\[
                   W_0=W\cap C^{-1}W
\]
has dimension three. It contains \(w,e_{20}\) and every grade-six
column supported on \(S\). That last subspace has dimension at
least one (twelve input dimensions against eleven early rows).
Moreover \(w,e_{20}\) are independent modulo that subspace.
Indeed \(e_{20}\notin E_6^+\); more generally if \(w+te_{20}\)
were in \(E_6^+\) then so would \(e_j-te_{20}\). Test its model
\(P\) against \((1-x)P\): the numerical read is zero at both
axes, so \(P=0\). The constant then gives \(t=0\), contrary to
\(e_j\notin F_6^+\). Hence the supported grade-six subspace is a
line, say \(\mathbb R R\), and \(W_0=\operatorname{span}(w,R,e_{20})\).
The swapped seam gives \(q_7=7\), since
\((F_7^-)^\perp=E_6^+\oplus\mathbb R e_{20}\).

If \(R_{12}=0\), it is supported on the last eight sites and has
nonzero model: a pure there would annihilate the full restricted
\(E_7^-\). Then \(W_0\) equals the subspace of \(W\) vanishing
at twelve (since \(V_{12}\ne0\)). It is clock invariant, because
\(C\) preserves that zero and maps \(W_0\) into \(W\).
Thus its supports use at most three labels. However \(R,AR,e_{20}\)
all lie in it by chronology, and the two Hermite transfers for the
nonzero model of \(R\) require five. Therefore \(R_{12}\ne0\).

There is now no pure grade-six witness at all: subtracting the
minimum nonzero-model witness from one would give a nonzero
grade-six column supported after twelve. Finally if the minimum witness
had degree at most five, \((C-c_j I)U\) would also be a grade-six
column supported after twelve and hence zero. Its weighted moments
would be supported on \(c_j\) only. Testing \(G\) against
\((x-c_j)^2G\) is paid and strictly positive, a contradiction.
Thus the minimum witness has grade exactly six. Similarly the
supported line has no member of grade at most five: its two advances
would remain in that line, impossible by the degree increase if its
model is nonzero, or by full opposite word rank if pure.

**Optional endpoint consequence for \(j\ne1\).** The model of
\(e_j\in E_7^+\) is orthogonal to \(\mathcal P_6\) since \(b_j=0\).
It is therefore a multiple of shifted Legendre seven, but vanishes at
zero by the literal first stage. Thus \(e_j\in F_7^+\) and
\(BF_7^+=F_6^-+C F_6^-\) by rank six. The right-hand side vanishes
at the literal terminal, so all forward grade-seven pures vanish
there. The final row has ordinary order at least seven, and its
Jacobi model has terminal read one, forcing \(b_{20}=1/56\).
This argument does not assert that weight when \(j=1\).

## Where the additional pairing is needed

Only one reflected seventh pure direction is missing from
\(F_6^-+CF_6^-\). It cannot kill \(w\), since it kills \(U\)
and has nonzero \(j\)-read. To obtain an extra supported grade-six
column one needs a new linear combination beyond \(R,e_{20}\) in
the kernel of that seventh row; the support and clock rank alone
already saturate. The next clock reads \(C^2w\), \(CV\) are
grade eight (and only their pairings through opposite grade five
are automatic). They do not individually have to stay in \(W\).

The accompanying [exact local rank calculation](dirk14-row12-bank.py), not an actual order-fourteen
tableau, shows why simply asserting more rank from these transfers
cannot work. On nine distinct real sites it realizes \(\dim W=4\),
\(\dim(W+CW)=5\), \(\dim W_0=3\), with the two genuine triangular
column advances, nonzero first receiver and all the indicated scalar
moments for \(R,w,V,AR,e_{20}\) (including terminal weight
\(1/56\)). Both extra clock columns really exit \(W\).
It does not satisfy the first reflected seam: the third local site has
clock zero and a nonzero weight, but its column in the fixture is zero.
Nor does it realize the full lower-grade rooted spaces. It makes no
claim about existence in this chart.

## The nonpure row-twelve case has full reflected sixth rank

Under the hypotheses of this note, \(r_6=9\). Indeed \(j=1\) is impossible here: the literal first row is zero, and \(h>2\) would make \(a_{21}=0,\ c_2=a_{22}\). The tight identity \(Ac=c^{\odot2}/2\) then makes row two zero as well. Its word reads agree with row one, contrary to full \(E_{11}^+\).

Let \(P\) be the model of \(R\). The preceding endpoint argument gives \(e_j\in F_7^+\), so \(w,V\) have models \(G,JG\), and \(G,P\) both vanish at the literal origin. Suppose \(r_6\le8\). The formal reflected room \(T_6\) has dimension \(7+q_6-r_6=12-r_6\ge4\), and its members vanish at reflected zero by the literal terminal. Write its members in forward coordinates as \((1-x)q(x)\), with \(q\in\mathcal P_5\). Let \(K\subset\mathcal P_5\) be the orthogonal complement of these \(q\)'s for the weight \(x(1-x)\). Thus \(\dim K\le2\).

Let \(D_6\) be monic of degree six, orthogonal to \(\mathcal P_5\) for the same weight. Pairing \(w,R,Cw,CR,V\) with the formal test room shows that \(G/x,P/x\) and the remainders of \(G,P,JG/x\) modulo \(D_6\) all lie in \(K\). Indeed these grade-seven columns are supported on the tail and annihilate \(H\), so that a scalar model \(Z\) satisfies \(\int_0^1 Z(x)(1-x)q(x)\,dx=0\); reducing \(Z/x\) modulo \(D_6\) preserves this test.

If \(G/x,P/x\) are independent, they span \(K\), which is invariant under multiplication by \(x\) modulo \(D_6\). At the six simple interior roots of \(D_6\), this is a diagonal action with distinct eigenvalues, so \(K\) is supported on exactly two evaluation coordinates. At the other four roots both \(G\) and \(JG\) vanish, since \(JG/x\) has the same reads as its remainder there. Thus \(JG\) has four double roots despite degree at most seven. This is impossible, and \(P=\kappa G\). If \(\kappa=0\), set \(u=R\); otherwise set \(u=w-\kappa^{-1}R\). In either case \(u\) is supported on \(S\), pure through grade seven, and \(u_{12}\ne0\).

There is no grade-five witness on the prefix through twelve, so choose a row \(v^{\mathsf T}\) supported there, with \(v_j=-1\), killing \(E_5^+\). Set
\[
                  A'=A+(a_{12,j}/u_{12})u v^{\mathsf T}.
\]
This is lower triangular, keeps the clocks, and clears column \(j\) through row twelve below its diagonal. In a marked-edge expansion, each surviving bottommost mark has child grade at least six, so every topmost marked branch uses at least seven vertices below its parent. Replace each such factor by its scalar child contraction times \(u\), inserted directly as a pointwise factor at the parent. Each term of \(u\) adds at most seven vertices when its root is merged with the parent. This does not increase total size, including when adjacent marked branches meet there, and its zero model makes the paid ordinary output vanish. Thus \(A'\) still has ordinary order fourteen. Either crop the unused stage or apply the stage-twelve cutoff to its now-later first receiver, a contradiction.

The direct-parent edit alone works even when \(j=1\), whenever a supported seventh pure with nonzero row-twelve read and the no-grade-five-witness condition are given. The literal-origin guard above is what excludes \(j=1\) from the particular row-twelve cell in the first place. The rank-nine nonpure cell still remains; there is no unrestricted stage-bound improvement.

The [exact retap example](dirk14-row12-direct-parent.py) pushes a
zero-weight stage's first tap from row three to four in an order-four
fixture, preserving all eight paid rooted outputs while changing two
of order five. It is a check of the edit, not an order-fourteen tableau.

The [rank-nine rooted tests](DIRK14-ROW12-RANK9-ROOTED-TESTS.md) give
the actual forward Gram identities and a cubic-square cone condition.
Both reject the local scalar fixture above, not the rank-nine tableau
case itself.
