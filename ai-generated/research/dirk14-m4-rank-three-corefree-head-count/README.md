# DIRK14 width-19 M₄ f₅=3: the omitted-root pocket has 9, 12, or 13 head labels

This is a purely real necessary classification, not a new stage bound
or the exclusion of the omitted-root pocket. Its hypotheses are exactly
those of the [omitted-clock packet](../dirk14-m4-rank-three-corefree-omitted-clock/README.md).
In particular \(k=0,z=2\), \(P\) is a monic quartic divisor of the
fixed degree-six Lobatto derivative \(D\), \(\tau,a\) are its omitted
roots, and the true head \(w=P(c)\) on every head-active entry outside
the one extra core clock \(\tau\). Write \(H\) for the distinct actual
head-active numerical labels, and \(T\) for the clean physical labels
at the roots of \(P\) that occur. All repeated stages and signed pools
are retained until justified below.

Then \(|H|+|T|=13\), every one of these labels has nonzero pooled
reverse head, and these are all nonzero pooled labels. The only
possibilities are
\[
 (|H|,|T|)=(9,4),\ (12,1),\ (13,0).
\]
In the first case ordinary weight is the literal positive eight-node
Lobatto rule, zero on all other physical stages. In the other cases
one has the explicit signed correction described below.

## 1. Count physical rows from the full numerical trace

The actual space \(D_{12}=P_7(c)+U_f+wP_8(c)\) is the entire physical
space. Within each label its restriction is spanned by the local
unit, \(w\), and the local \(U_f\) vectors. Therefore two rows with
the same values of those generators on a single block cannot be
distinct physical rows. For a block outside \(\tau\) and the
separate cubic mask clock, the only types are a clean row (\(w=0\))
and a dirty head row (\(w=P(c)\ne0\)), at most one each. The
separate cubic mask, if it is not at \(\tau\), consists of one
physical row: \(h\) is one nonzero constant there, \(w=0\), and
the extra core is absent. This counts one core dimension even if
another clean or dirty row shares its numerical clock.

At \(\tau\) the omitted-clock packet gives a unique clean row of
positive weight \(\beta_\tau\) and nonzero \(q\). Every other
\(b\)-value there is zero, the row \(b\) and row \(q\) are independent,
and the local \(U_f\) is their common kernel. If its dimension
is \(m\), the block therefore contains exactly \(m+2\) physical rows.
Here \(q w=P(\tau)\,q\mathbf 1\ne0\) on the block, so \(\tau\)
really contributes one head label. This accounts for the same
\(1+1+m\) as in an ordinary clean-plus-dirty-plus-core block,
without identifying the individual hidden rows or their amplitudes.

In total, width 19 equals \(\#\text{clean}+|H|+2\).
The four clean labels \(0,a,\tau,1\) are mandatory, and every
other clean label is in \(T\), so \(|H|+|T|=13\).
Moreover \(H\cap\mathrm{roots}(P)=\varnothing\) by the head
formula away from \(\tau\) and \(P(\tau)\ne0\).

## 2. The literal pooled q is barycentric

The actual \(q\) vanishes at the three forced clean rows \(0,a,1\)
and on the separate singleton \(h\)-mask, if present. All remaining
coordinates are at labels in \(H\cup T\), including the whole
\(\tau\) block. Its pool at \(\tau\) is nonzero by the previous
packet. The terminal identity with \(G+PS=0\) and
\(\deg S=3\) implies, numerically,
\[
 B(c)=-(C-I)(u_s+wS(c)),\qquad B=(x-1)G.
\]
When reducing a scalar polynomial of degree at most eleven modulo
\(B\), the quotient has degree at most three. The right side above
then produces only local core and \(w\)-polynomial terms of degree
at most \(3+1+3=7\). These, and the scalar remainder through degree
seven, belong to \(D_{11}=P_7(c)+U_f+wP_7(c)\). Since \(q\) annihilates
\(D_{11}\), the actual pooled \(q\) has all scalar moments through
degree eleven zero. A nonzero row with those vanishing moments
requires at least 13 distinct pooled labels by Vandermonde.
Because \(|H|+|T|=13\), all these pools are nonzero.

For \(H_*(x)=\prod_{\xi\in H}(x-\xi)\), \(P_T(x)=\prod_{\lambda\in T}(x-\lambda)\),
and \(L=P_T H_*\), the resulting one-dimensional moment kernel is
\[
 q_{\mathrm{pool}}(\lambda)=\kappa/L'(\lambda),\quad
 \lambda\in H\cup T,\quad \kappa\ne0.
\]
Indeed, the leading coefficient in Lagrange interpolation gives
\(\sum_{\lambda}f(\lambda)/L'(\lambda)=0\) for \(\deg f\le11\);
each denominator is nonzero, and Vandermonde gives dimension one.

The actual weighted head \(bw=qB_2(c)\), with \(\deg B_2\le2\),
has \(B_2(\tau)=0\). Each \(\lambda\in T\) is a single clean
row, with \(q_\lambda\ne0\) by the pooled result, so it too
forces \(B_2(\lambda)=0\). If \(|T|\ge2\), this makes \(B_2=0\).
Then literal \(b\) is confined to the clean physical sites, since
\(bw=0\) and \(bU_f=0\) pointwise. Those sites must use all eight
Lobatto labels with their exact positive weights: extend the
weights by zeros to \(\Lambda\), and solve the ordinary moments
through degree seven by Vandermonde. Consequently \(T\) consists
of all four \(P\)-roots and \(|H|=9\). If \(|T|\le1\), then
\(|H|=12\) or 13 and \(B_2\ne0\), because vanishing otherwise
would give the same eight-clean rule.

## 3. Exact correction from the Lobatto rule

In either nonzero-\(B_2\) case put
\[
   W=P H_*,\qquad B_1=B_2/P_T.
\]
This division is exact because \(B_2\) vanishes at \(T\).
Both widths give \(\deg B_1\le |H|-11=\deg W-15\).
Let \(\delta_\lambda\) denote ordinary weight pooled by the actual
numeric clock, minus the pooled weight of the standard Lobatto
rule (set absent weights to zero). The four mandatory clean weights
are already their Lobatto weights, whether or not a head row shares
the clock. Away from the set of roots of \(W\) the signed difference
is zero, because \(bU_f=0\) and there are no other clean or head
labels. At an actual head label \(\xi\ne\tau\), after subtracting
any known clean contribution, the only difference is the one
dirty head row's weight. Its \(q\) is the entire local \(q\) pool
because the possible other rows are known \(q\)-zero there.
Using true \(w=P(\xi)\) and \(bw=qB_2\), this gives
\[
 \delta_\xi=\frac{q_{\rm pool}(\xi)B_2(\xi)}{P(\xi)}
           =\frac{\kappa B_1(\xi)}{W'(\xi)} .
\]
At \(\xi=\tau\) there is no difference, and the last formula
still holds because \(B_2(\tau)=0\) and \(P_T(\tau)\ne0\).

The candidate row \(\kappa B_1(\lambda)/W'(\lambda)\) has zero
moments through degree thirteen, by the same leading coefficient
argument since \(\deg(B_1x^j)\le\deg W-2\) for \(j\le13\).
The true \(\delta\) has those zero moments by authenticated
ordinary quadrature. Their difference already vanishes at every
head label and is supported at at most four \(P\)-roots, so is
zero by Vandermonde. Thus for *every* \(W\)-root
\[
   \delta_\lambda=\kappa B_1(\lambda)/W'(\lambda).
\]
In particular, at each missing clean \(P\)-root \(\mu\notin T\),
\(b\) has zero pool (a possible separate core mask has zero weight),
and the measured contact is
\[
  -\beta_\mu P'(\mu)H_*(\mu)=\kappa B_1(\mu)\ne0.
\]
This immediately fixes the parity of dirty nodes in the gaps between
missing \(P\)-roots by comparing the signs at their endpoints; it
does not yet fix their physical chronology.

The classification uses exact interpolation and the existing
rank/grade and terminal identities, not a numerical invariant,
and no new scalar arithmetic oracle or native RK claim is needed.
