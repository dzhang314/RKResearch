# A last-row projection cap for the three-copy 9+11 DIRK14 fold

This is a real obstruction to the proposed five-mark completion of
the [three-copy nine-old fold](../dirk14-nine-old-latest-clean-restore/README.md).
It is independent of the old Jacobi scale, of the six moving
parameters, and of which of the five available scalar labels is
chosen last. It also gives a four-mark cap on the entire
repeat-free disjoint fold. Not an unrestricted width-twenty
lower bound.

## Literal hypotheses and actual weighted reads

Use \(X=1-c\), real polynomials \(P_d\) of degree at most \(d\),
and \(J=\int_0^X\). In the old block there is a degree-five
decoder \(D\) reproducing \(P_5\) and exact on actual rooted
stage vectors through size six. Its three distinct literal
copies are evaluation and primitive rows on **every** old
input, with no degree-six top-coordinate correction. One copy
is \(c=0\), so their reflected cubic hull \(B\) has \(B(1)=0\).
All active old weights are on those copies. In the \(n\)-row
late block let
\[
  Z(v)=v_{\rm late}-E D(v_{\rm old}),\qquad
  (Av)_{\rm late}=E J_c D(v_{\rm old})+N Z(v),
  \qquad J_c=\int_0^c .
\]
In reverse chronology \(N^T\) is lower triangular. The scalar
weights on all physical sites are real signed and integrate
\(P_{13}\) exactly, with repeated or zero masses permitted.

For each actual rooted grade let \(Z_m\) be the span of the
late residuals through size \(m\). Assume that \(Z_7\) contains
the evaluations of a three-dimensional polynomial space
\(U\subset B P_3\), and \(Z_8\) contains the evaluations of
\(B P_4\). These are actual old-band hypotheses: in particular
both are supplied by the exact nine-old banks. Write
\(W_m=Z_m^\perp\) in the late coordinate space.

The literal evaluation and integration identities give
\[
         Z(Av)-N Z(v)\in B P_3,\qquad
         Z(Xv)-X Z(v)\in B P_3 .
\]
The left differences are scalar polynomials of degree at most
six, and vanish wherever the old evaluation and integration
copies are literal. Thus \(N^T W_m\subset W_{m-1}\) for
\(m\ge8\), since a unary graft adds one node. The second
identity similarly gives \(X W_m\subset W_{m-1}\) by an added
leaf, since \(Xv=v-cv\).

For \(0\le j\le6\) define the raw weighted transpose defects
\[
     D_j=N^T(b_{\rm late} X^j)-b_{\rm late}JX^j.
\]
The actual weighted primitive comparison on any input \(v\) is
\[
 b^T X^j A v-b^T (JX^j)v=D_j^T Z(v).
\]
For the scalar part use the two decoded polynomials, degree
at most \(j+6\), and integration by parts. At \(X=1\) the
primitive in \(c\) vanishes, and at \(X=0\) the primitive in
\(X\) vanishes. At actual ordinary order fourteen the tree
comparisons give \(D_j\perp Z_{13-j}\), hence \(D_j\perp Z_7\).
Both sides are actual readouts: for a child of size at most
\(13-j\), add the appropriate number of leaves and expand
powers of the affine reflected clock.

## Project away only the last reverse position

Let \(\pi\) remove the last chronological reverse position,
with scalar clock \(x_*\). We claim
\[
                          \boxed{\dim \pi W_8\le n-7.}
\]
Choose any \(d\)-dimensional subspace \(M\subset W_8\) with
injective restriction to the first \(n-1\) positions.
In the space of pairs \((p,w)\in P_6\oplus M\), impose
\(\pi(b_{\rm late}p)=\pi w\). Rank-nullity gives at least
\(7+d-(n-1)=8+d-n\) independent pairs. Projection onto \(p\) is
injective: if \(p=0\), restriction forces \(w=0\). No injectivity
of scalar sampling is required, even at repeated or zero weights.

The discrepancy \(e=b_{\rm late}p-w\) is supported only at the
last reverse slot. Causality of \(N^T\) keeps \(N^T e\) supported
there. Let \(\Phi=B(X)(X-a)\) be squarefree and vanish at
that omitted clock. Use \(a=x_*\) if \(B(x_*)\ne0\); otherwise
choose an arbitrary \(a\) different from the three old roots,
since \(B\) itself already vanishes at \(x_*\). Let
\[
 U'=
 \begin{cases}
 \{q\in U:q(x_*)=0\},&B(x_*)\ne0,\\
 \{q\in U:q(a)=0\},&B(x_*)=0 .
 \end{cases}
\]
Then \(\dim U'\ge2\), \(U'\subset\Phi P_2\), and its test
polynomials vanish at the omitted clock in either case.

Test the pairing against \(\Phi P_3\subset B P_4\). The error
at the last coordinate is killed and \(w\) annihilates it,
so \(\int\Phi p P_3=0\): all old terms vanish and the
degree is at most \(4+6+3=13\).
For the transposed pairing, \(N^T w\perp Z_7\), and
\(N^T(b_{\rm late}p)-b_{\rm late}Jp\) is a combination
of the \(D_j\), again killing \(Z_7\). Test by \(U'\)
to kill \(N^Te\), obtaining \(\int (Jp) U'=0\), of degree
at most \(7+6=13\). These two exact conditions depend
only on the geometry, not on the paired \(w\).

Write \(F=Jp\). Integration by parts gives
\(\int F(\Phi P_3)'=0\) from the ordinary tests; the boundaries
vanish since \(F(0)=0,\Phi(1)=0\). The subspace
\((\Phi P_3)'\) has dimension four in \(P_6\). It is disjoint
from \(U'\): if \((\Phi q)'\) vanishes at all four distinct
roots of \(\Phi\), then \(\Phi'(\beta)q(\beta)=0\) at them
and \(q\in P_3\) must vanish. Thus there are at least six
independent test polynomials in \(P_6\). In the positive
definite real pairing \(\int_0^1 Xfg\) on \(P_6\), the
polynomial \(F/X\in P_6\) annihilates all six. Its allowed
space has dimension at most one. The map \(p\mapsto F/X\)
is injective. Consequently \(8+d-n\le1\), as claimed.

For \(n=11\) the first ten reverse positions therefore see
at most four independent grade-eight marks. The separated
independent \(D_5\) fixture already sees five after six
physical reverse rows, so no placement of the remaining
slots can complete it in either old restored bank. It is
irrelevant which old Jacobi scale or signed scalar rule is used;
the full, untruncated Jacobi rank condition misses this additional
chronological test. Allowing an overlapping last clock does not
evade this early restriction.

## A shared last reverse slot is a genuine redundant stage

If \(B(x_*)\ne0\), then the pure last-position covector is
not in \(W_8\) (test \(B\)). Thus in that case the full
\(W_8\), not just its restriction, has dimension at most
\(n-7\). If \(B(x_*)=0\), the earliest forward late row
coincides with an actual old integrated copy \(\kappa\).
Because its only forward late donor is itself, its literal
action is
\[
 (Av)_*=(A_{\rm old}v_{\rm old})_{\kappa}
                   +d(v_*-v_\kappa).
\]
For every rooted stage vector, equality of these two
coordinate values follows inductively for all children
and then their product. This is an exact clone even if
the raw diagonal \(d\) is nonzero; it need not be a quoted
duplicate row of the matrix.

Delete this clone, merge its weight into that old copy,
and substitute its coordinate by the old coordinate in
each later row. All rooted weighted outputs are unchanged.
The remaining block still has the same literal fold, with
the principal submatrix of \(N\): for arbitrary retained
inputs the omitted \(Z\) is identically zero, since \(D\)
evaluates literally at the copied site. The retained
\(Z_7,Z_8\) hypotheses are likewise unchanged as polynomial
evaluation containments. In a 9+11 candidate this
compression gives ten late physical rows, with cap three
on their first nine reverse positions. Thus a proposed
localized fifth at an old overlap cannot rescue four
already independent early marks either.

## Repeat-free disjoint corollary

Assume now eleven distinct late clocks disjoint from the old
copies and all late weights live. The scalar bushes imply
\(B P_{m-4}\subset Z_m\) for \(8\le m\le13\): start with
\(B P_4\) in \(Z_8\), then adjoin each scalar bush of degree
\(m-1\). Its residual polynomial vanishes at the three
copies and has that degree with unit leading term, since
\(D\) has degree at most five. This description is valid
on the actual late slots.

By leading-cardinal cancellation and Vandermonde rank,
annihilating \(B P_d\) on eleven distinct late sites is
equivalent to \(K P_{9-d}\), with
\(K_i=1/[B(X_i)L'(X_i)]\) and monic late hull \(L\).
So \(D_0\) has constant numerator and \(D_1\) at most
linear; if nonzero their six or five time pads would lie
in \(W_8\) and be independent. The cap gives \(D_0=D_1=0\).
On the actual reverse conjugation
\(\widehat A=\operatorname{diag}(b_{\rm late})^{-1}
N^T\operatorname{diag}(b_{\rm late})\),
the first clock is therefore zero, from its scalar
\(1,X\) tests. The first proper row has
\(h=(D_2/b_{\rm late})=X^3/6\) there.
The raw \(H=D_2\ne0\) has numerator degree at most two
and at least nine live entries. Its four time pads exhaust
\(W_8\), namely \(W_8=H P_3\).

For \(j=2,\ldots,5\), pad \(D_j\) up to \(5-j\) times;
all these vectors lie in \(H P_3\). Comparison on at least
nine live sites then gives the actual ratio
\(D_j=H T_j\) with \(\deg T_j\le j-2\). For the marked
\(N^T(H X^q)\) use the unary map and pad up to \(2-q\) for
\(q=0,1,2\); its ratio over \(H\) has degree at most \(q+1\).
Thus the *full* surviving possibility at order fourteen
is the same actual four-mark causal flag, with \(h=H/b\):
\[
 \widehat A p=Jp+h T(p)\quad(p\in P_5),\qquad
 \widehat A(h X^q)=h R_q\quad(q=0,1,2).
\]
The [local fifth-contact proof](fifth-contact.md) rules this
out on distinct clocks, using \(H\perp BP_7\) and ordinary
scalar exactness. This corollary is stronger than excluding
the independent-fifth search alone.

## A one-repeat boundary for any future variant

If exactly one late pair repeats and all its numerical sites
are disjoint from the old clocks, the projection cap still
holds. Sending a raw covector to its sums within equal-clock
fibers has one-dimensional kernel \(G\), the pair difference.
In grades thirteen and twelve, pooled vectors annihilate
\(BP_9\) or \(BP_8\) on ten distinct sites. Consequently
\(\pi_{\rm pool} W_{13}=0\); also a nonzero pooled vector in
\(W_{12}\) has constant cofactor numerator and would have five
independent clock pads in \(W_8\), impossible. Thus \(D_0,D_1\)
are local pair differences if nonzero.

If either is nonzero, \(G\subset W_8\). A nonzero pool of
a member of \(W_{11}\) has numerator of degree at most one,
so four independent pooled pads to \(W_8\) together with
\(G\) would again violate the cap. Hence \(W_{11}\) is local.
The unary inclusion applied to the nonzero \(D_0\) or \(D_1\)
now makes \(G\) invariant under the actual \(N^T\).
The quotient that pools the two equal clocks is causal:
eliminate the earlier member's coordinate into the later
one and keep the others, which never refers to a future
retained output. All \(D_0,D_1,D_2\) vanish in this quotient.
At the first nonzero quotient coordinate of \(\bar b X\)
the exact scalar \(X,X^2\) inputs give the same diagonal
equal to \(X/2\) and \(X/3\), a contradiction. Such a coordinate
exists whenever at least one singleton has a nonzero weight
and nonzero clock, in particular in the live one-repeat
chart. Therefore a live one-repeat variant, if viable,
still has \(D_0=D_1=0\), and must use a nonflat **four-mark**
continuation or a changed grade structure, not the
separated independent fifth.

No repeated four-mark chart is adjudicated here. A different
old fold with a two-dimensional grade-seven band, or a
weighted primitive comparison with another early correction
term, is outside this proof.
