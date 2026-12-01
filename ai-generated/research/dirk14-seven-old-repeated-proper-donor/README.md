# One genuinely repeated proper donor: an exact real 20-stage order-ten fixture

This is a literal lower-triangular real 20-stage tableau of exact ordinary
order ten. Its scalar clocks are not reflection symmetric. One live proper
repeat creates an actual unary size-eight vertical direction and two
independently movable reads of the true next adjoint. These are **not** two
different clock factors for its padded adjoint. On this **fixed scalar rule**,
ordinary order twelve is impossible in the stated old-bank/local-defect
chart, even with arbitrary causal raw coefficients and repeat split. This
does not improve the real order-fourteen width bound.

## Exact scalar rule and causal attachment

Keep the seven [literal old rows and their degree-four decoder](../dirk14-seven-old-two-proper-repeats-p4/README.md).
Only the old endpoints have output weights. The physical new chronology is:
two zero-weight helpers at forward clocks \(1/5,2/5\) (their new-to-new rows
are zero), the early live pair member, nine ordinary weighted rows, then
the other live pair member. The live pair weights are \(+1,-1\) in the
fixture, with the same strict proper reverse clock \(x\).
Write \(X=1-c,\ U=2X-1,\ B(U)=U^2-1\), and let \(I\) denote normalized
integration over \([-1,1]\). The nine ordinary \(U\) labels in physical order
are
\[
 r_-,s,t,v,r_+,p_1,p_2,p_3,p_4,\qquad
 (r,s,t,v)=(-1/2,-1/3,1/3,51/100),\quad r_-=r_+=r,
\]
where \(p_i\) are the increasing roots of the monic quartic \(P\).
Put \(H=B(U)(U-r)(U-s)(U-t)(U-v)P(U)\). The four exact
equations \(I(U^jH)=0\), \(0\le j\le3\), give a square linear system
for the nonmonic coefficients of \(P\), with determinant
\(7159656733616/20790953191553466796875\). The four disjoint rational
isolators with strict endpoint sign changes prove four simple proper
roots. The nonzero \(U^9\) hull coefficient rules out reflection symmetry.
The replay checks all other clock separations, including guards against
coincidence with the proper old clocks and helpers.

At the ten distinct roots of \(H\), the cardinal weight is
\(\kappa(y)/H'(y)\), where
\(\kappa(y)=I((H(T)-H(y))/(T-y))\). They are all live. Split the \(r\)
weight equally between \(r_-,r_+\) and keep the pair's cancelling weights
separate. Polynomial division by \(H\) proves exactness through degree 13:
the quotient has degree at most three and the remainder less than ten.

Let \(Jq(U)=\frac12\int_U^1q(T)\,dT\), the true forward primitive to
\(c=(1-U)/2\). For
\[
 L=B(U)(U-r)(U-s)(U-t),\qquad P_6=P(U)(U-r)(U-v),\qquad
 u=2x-1=\frac{I(P_6J(UL))}{I(P_6JL)}
       =\frac{1237838263290730}{2536886881044829},
\]
the denominator is nonzero and \(I(P_6J((U-u)L))=0\). This is the
first genuine six-output chronology equation. All moment identities
used to obtain the scalar sites and this attachment are exact rationals.

## Causal weighted block, true old inputs, and conservation

The three restores are
\[
 S_j(c)=c(c-1)\left(c^j-\frac6{(j+2)(j+3)}\right),\qquad j=1,2,3.
\]
They span the integral-zero subspace of \(c(c-1)P_3\). Their first three
new evaluations (two helpers and the early pair member) are invertible:
the only possible kernel polynomial is a multiple of
\(B(U)(U-1/5)(U-3/5)(U-u)\), with nonzero normalized integral
\(13366835753670104/63422172026120725\). Each active raw lower-triangular
row uniquely restores \(NS=JS\) in those already available first three
columns. There is no division by a helper weight.

For an original physical elementary stage profile \(\Phi_\tau\), write
\(z_\tau=\Phi_{\tau,\rm new}-\operatorname{ev}D(\Phi_{\tau,\rm old})\).
The exact old-field check proves purity of the decoder through size five,
the size-six polynomial discrepancies in the three restores, and pure
old endpoint values through seven. Hence all active primitive inputs
of size at most six give pure primitives; zero-helper profiles depend
only on unchanged old inputs. The original \(Z_7=\operatorname{span}
\{z_\tau:|\tau|\le7\}\) is exactly evaluated \(BP_4\) plus the two helper
units. The coefficient rank seven is checked from all 85 actual trees;
evaluation is injective since there are more than four distinct proper
active sites. Modulo the three restores, the unique representatives with
first three entries zero are \(W=\operatorname{ev}(B(U)(U-u)P_3)\),
with helper and both pair entries zero.

Write \(M_{ij}=w_iN_{ij}\) in the ordinary block. For \(q\in W\), give
the \(r_-\) and \(s\) outputs zero. The remaining seven ordinary outputs
are at the roots of \(P_7=(U-t)P_6\); assign their weighted values by
\[
 M_iq=I(\ell_i Jq),\qquad
 \ell_i(T)=\frac{P_7(T)}{(T-U_i)P_7'(U_i)}.
\]
They match the seven required moments. This is causal at \(t\):
the kernel of the first three distinct \(W\) evaluations is generated
by \((U-u)L\), on which the required \(t\) output is zero by the
six-output attachment above. Every later ordinary row sees four
independent evaluations. For each ordinary column \(j\), correct only
the last ordinary row so that
\[
 \sum_i(X_i-x)M_{ij}=w_j(X_j^2/2-xX_j).
\]
The divisor \(X_{\rm last}-x\) is live. The correction kills \(W\) by
the already matched first two moments and integration by parts.
Set \(w_fN_{fj}=w_jX_j-\sum_iM_{ij}\) in the terminal row, with \(N_{ff}=x\).
This makes its \(W\) output zero; the early pair output there is zero by
chronology. For
\[
 D_m=N^\top(wX^m)-wX^{m+1}/(m+1),\qquad
 d=D_1,\quad h=N^\top d,\quad g=N^\top h,\quad k=N^\top(Xh),
\]
the true \(D_0,d\) vanish in the ordinary columns and \(d_f=-x^2/2\).
All \(D_0,\ldots,D_6\) annihilate \(W\) by the seven moments.
They annihilate the restores by scalar precision and integration by
parts; both old endpoints contribute zero since \(S_j\) has the endpoint
factor and zero integral. Thus \(D_0=0\) and the actual \(d\) equals the
vector \((x^2/2,-x^2/2)\) supported on the two pair members: their
respective discrepancies are supported on the first three positions
and annihilate the live restore matrix. Also \(h\) kills \(W\) by the
two zero pair outputs and kills the restores by \(d^\top JS=0\).
Therefore \(D_1,\ldots,D_6,h\) all annihilate \(Z_7\).

Rebuild \(A_{\rm new,old}=JD-NED,\ A_{\rm new,new}=N\), where \(ED\)
evaluates the old decoder. It is literally lower triangular and has
row sums \(c\), since \(D\) preserves the constant. Its physical
adjoint lift is \(\widetilde D_m=(-(ED)^\top D_m,D_m)\) by integration
by parts on each degree-four old coordinate cardinal: the decoder
reads the two endpoints exactly and the actual last old row is \(JD\)
at 1. The replay checks the 20 row sums and seven original lifts.

## Two independent donor modes, not two different padded labels

Put \(E=e_{r_-}-e_{r_+}\) and
\(a=e_{r_-}/w_{r_-}-e_{r_+}/w_{r_+}\). The row \(V\) supported on the
first three new positions and \(r_-\) is normalized to one at \(r_-\)
and annihilates the restores. For \(q_0=B(U)(U-u)(U-r)(U-s)\) and
\(q_*=B(U)(U-u)\) in \(W\), \(Vq_0=0,\ Vq_*\ne0\).
On the last two ordinary rows and terminal row (three distinct \(X\))
put \(F_i=1/(w_i\prod_{j\ne i}(X_i-X_j))\), and zero elsewhere.
The first two weighted power moments of \(F\) vanish and
\(\zeta=d^\top F=d_fF_f\ne0\). Both changes
\[
                    N_{\alpha,\beta}=N+\alpha aV+\beta F E^\top
\]
are causal and preserve the restores, actual \(D_0\), and local \(d\).
For the other \(D_m\) the first change cancels at the same clock and
the second is supported along \(E\), which annihilates \(Z_7\).
The new \(h=h+\beta\zeta E\) still kills \(Z_7\). On that space the
actual adjoint read is
\[
 g_{\alpha,\beta}^\top q
 =g^\top q+\beta\zeta E^\top Nq+
 \alpha\left(\frac{h_{r_-}}{w_{r_-}}-\frac{h_{r_+}}{w_{r_+}}
       +\beta\zeta(1/w_{r_-}+1/w_{r_+})\right)Vq .
\]
The \(\beta\) term acts nontrivially on \(q_0\): the true \(r_+\)
weighted output there is
\(-11044934509065596388258662937472/6446503264515738285657265186842405\)
and the \(r_-\) output is zero. This also proves a genuine vertical
difference among the original unary size-eight residuals, since
an evaluated decoder polynomial cannot distinguish equal clocks.
The \(\alpha\) term vanishes on \(q_0\) and is nonzero on \(q_*\) for
all but one \(\beta\); the strict check finds \(\beta=0\) works.
The two \(g\) reads are thus independent. The change in \(k\) is,
however, \(X_r\) times the change in \(g\) on **all** of \(Z_7\):
both visible update terms come from that same scalar label.

## Exact ordinary order ten, and partial reads at higher size

Shallow trees (all children of size at most six) have pure weighted
primitives, so scalar quadrature proves exact output through size 14.
A nonshallow tree of size at most eight is unary with a size-seven
child, whose unary residual is \(N z_\tau\) plus an evaluated
decoder correction. It cancels against the local \(d\) at the two
equal clocks, and \(h\) annihilates \(Z_7\); hence \(d\perp Z_8\).

A remaining tree of size \(\le10\) has one child of size \(\ge7\),
with other children of total size \(p\le2\) and primitives pure
even on the helpers. The original \(\widetilde D_0,\ldots,
\widetilde D_p\) applied to that child's profile vanish: all are paid
for size seven, at most \(d\) is used for size eight, and only \(D_0\)
is needed for size nine. Therefore the output equals the integrated
read against \((1-c^{p+1})/(p+1)\) on that child's profile, up to its
pure sibling constant. This expresses the target in terms of the
smaller tree and the tree with \(p+1\) added leaves at the child's
own root. The latter has the same total size and strictly smaller
largest child. The exact elementary targets agree by that same
integral, proving order ten by induction on (size, largest child).
With a single size-seven child and \(p\le6\), the read is exact
because the child already has a pure weighted profile and all six
defects are paid. This proves the retained max-child-seven family
through order 14, not full order 14.

The fixture uses \((\alpha,\beta)=(1,0)\). The separate interval
census encloses all 1,205 rooted identities through size ten and all
336 retained size-seven-child paddings; equality follows from the
algebra, not from the enclosures. It strictly **fails** the size-eleven
condition with two leaves and a size-eight bush as root children,
\(88 b^\top(c^2\odot A(c^7))=1\). Thus the ordinary order is exactly ten.
Of the 1,842 size-eleven checks, 575 are strictly separated; no equality
claim is made about the others.

## Fixed-rule obstruction to order twelve, with arbitrary causal raw solve

Keep the prescribed scalar rule/chronological labels, old fold and
restores, actual \(D_0=0\), localized \(d_i=w_i x^2/2\) on the two
opposite pair members and \(D_1,\ldots,D_6\perp Z_7\). Here the repeat
split can be any nonzero split of its fixed pooled weight, and the pair
magnitude can be any nonzero real. No \(D_2\) tie is imposed.

Order 12 would force \(d\perp Z_{10}\) by the true one-leaf read
\(b^\top[c\odot A\Phi_\tau]\), compared with the output reads of
\(\Phi_\tau\) and \(c^2\Phi_\tau\), all of order \(\le12\).
One unary step gives \(h\perp Z_9\) by the local cancellation.
Adding the original size-eight and size-nine bushes to \(Z_7\)
shows \(h\) annihilates the two helper units and \(BP_6\);
the bushes have pure row-sum profiles and nonzero leading coefficients.
A further unary and one-leaf padded step both apply to all of \(Z_7\)
and give \(g,N^\top(Uh)\perp Z_7\). The unary and padded old decoder
corrections vanish at the old endpoints and have degrees at most five
and six, respectively, so are already killed by \(h\).

With the co-site included there are nine distinct proper labels,
the roots of \(Q=P_7(U-s)(U-u)\). The pooled \(h\) is
\(R(y)/(B(y)Q'(y))\) for a linear \(R\): this is exactly the
Vandermonde annihilator of the seven scaled power moments.
On ordinary sites the ratio to pooled weight is
\(R/((U-u)\kappa)\); the later repeat ratio has an extra split \(\gamma\).
For each \(q_j=U^j q_0,\ j=0,1\), the helper, early pair, first repeat
and \(s\) output rows vanish by causality. The final pair output
vanishes by \(h^\top q_j=d^\top Nq_j=0\). The seven remaining true
weighted outputs are therefore \(f_j(y)=I(\ell_y Jq_j)\), forced by
\(D_0,\ldots,D_6\). The two original high adjoints require
\[
 \mathcal F_j(R)+\gamma f_j(r)=0,\qquad
 \mathcal F_j(UR)+r\gamma f_j(r)=0,\qquad
 \mathcal F_j(p)=\sum_{P_7(y)=0}\frac{p(y) f_j(y)}{(y-u)\kappa(y)} .
\]
In the quotient \(\mathbb Q[U]/(P_7)\), put
\(f_j(y)=n_j(y)/P_7'(y)\) and reduce \(pn_j/((U-u)\kappa)\).
Its degree-six coefficient equals \(\mathcal F_j(p)\) by Lagrange
interpolation. The inverse exists by the checked exact gcd.
The first three rows in the basis \((1,U,\gamma)\) reduce to
\[
 \begin{pmatrix}
 42307&55736&25828\\3694&30114&40216\\55736&54185&52607
 \end{pmatrix}\pmod {65521};
\]
the determinant is 16146, and the independent full rational matrix
has rank three. Thus \(R=\gamma=0\). But at the final ordinary
reverse clock \(y\), only its own and the terminal rows are reachable.
Their true \(D_0=0\) and localized \(D_1\) give
\(h_y=-x^2 w_y y^2/[4(x-y)]\ne0\), a contradiction.
This is not an obstruction on moving scalar geometries or on other
DIRK topologies.

## Replay

The only executable predecessor is the old bank
[reader](../dirk14-seven-old-two-proper-repeats-p4/replay.py), from the
patch SHA-256
73fe27774af2c6dbbff363ce8344eada643c5254dcbeea09726d824292793b7f.
Python 3, SymPy, and python-flint are required.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
