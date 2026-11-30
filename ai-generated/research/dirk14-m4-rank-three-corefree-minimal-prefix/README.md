# DIRK14 width-19 M₄ f₅=3: early head labels in the omitted-root pocket

This is an exact conditional chronology refinement, not a whole-chart
exclusion. Assume the real terminal-one C(2) full-E₁₁ width-19 M₄
[f₅=3, k=0, z=2 omitted-root pocket](../dirk14-m4-rank-three-corefree-omitted-clock/README.md).
Use a monic quartic head divisor \(P\mid D\) and let \(\tau,a\)
be the two omitted proper roots. Monic normalization is allowed in
the contrast by scaling the true grade-four \(v=Ah\) and its head
together; the literal \(Ah\) is a fixed nonzero multiple of that
scaled \(v\). Let \(i_a\) be the actual clean row at \(a\).
Let \(X\) be the distinct true head-supported numeric labels
outside \(\tau\) that occur **before** \(i_a\). A head label can be
zero; physically repeated labels are counted once.

Then \(|X|\ge4\). If \(0\in X\), then \(|X|\ge5\).
If \(|X|=4\), necessarily \(0,a\notin X\), and its four labels
are exactly the roots of a one-parameter quartic
\[
  P-\ell x(x-a)V(x),\qquad \ell\ne0,1,
\]
where \(V\) is a fixed monic quadratic determined by the ordered
pair \((a,\tau)\) and two exact left primitive contacts. The pencil
itself is not claimed impossible here.

## 1. Genuine grade-five prefix tests at the first proper clean row

Let \(Q=(x-\tau)P\), and keep the actual clean contrast
\(\Theta\) from the omitted-root packet. The grade-six input
\(C\Theta=aQ(a)e_{i_a}+Q(1)e_s\) proves
\[
  (Ae_{i_a})_{\text{clean }r} = J[xQ](r)/(aQ(a))
\]
at every proper clean \(D\)-root \(r\). Here \(Ae_s=0\) and the
true \(F_7\) primitive error vanishes on every clean row. The
[previous fixed quintic check](../dirk14-m4-rank-three-corefree-rational-head/README.md)
has all 36 \(J[xQ](r)\) nonzero (here \(Q\) is precisely the monic
quintic omitting \(a\)). In particular \(i_a\) is chronologically
the **first proper clean row**, and its physical diagonal is nonzero.

For any \(T\) of degree at most four and any \(\mu\in\mathbb R\), use
the exact grade-five input
\[
 \Xi=(C-\tau)(T(c)-\mu v-\alpha h),
\]
where \(\alpha h\) clears the separate literal \(h\)-mask if present.
When \(h\) is at \(\tau\), the whole block is killed outright. Set
\(T(0)=0\), and \(T(\xi)=\mu P(\xi)\) for all labels \(\xi\in X\).
These conditions make \(\Xi\) zero on the entire literal prefix
before \(i_a\): every earlier proper row is a dirty head outside
\(\tau\), a pure local mask, or in the killed \(\tau\) block. At zero
the dormant input vanishes, and if an earlier active zero exists
the \(X\) condition also clears it. At a clock with a separate
cubic mask there can also be an unmasked dirty head, which is
correctly included in \(X\).

The true grade-seven commutator \(CA-AC-A^2\) applied to this input
is zero at the clean row \(i_a\). There its actual value is
\(-a_{i_a i_a}^2\Xi_{i_a}\) by the entire earlier prefix zeros.
Since the diagonal is nonzero, \(T(a)=0\). The true primitives
on \(\Xi,C\Xi\) then both have zero numerical value there; their
errors cost \(F_6,F_7\), respectively, which are zero on clean
rows. We obtain **for every such** \((T,\mu)\):
\[
 T(a)=0,\qquad J[(x-\tau)T](a)=0,\qquad
 J[x(x-\tau)T](a)=0. \tag{*}
\]
This argument uses neither an informal deletion of hidden \(\tau\)
rows, nor any commutator with unknown grade-eight leakage.

## 2. Classification of all prefixes with at most four labels

If \(0\notin X\) and \(a\in X\) with \(|X|\le4\), interpolate with
\(\mu=1\) at the at most five distinct nodes \(0\) and \(X\).
Then \(T(a)=P(a)\ne0\), contrary to \((*)\). If neither \(0\)
nor \(a\) is in \(X\) and \(|X|\le3\), choose \(\mu=0\) and the
polynomial with simple roots \(0\) and \(X\); it does not vanish
at \(a\). In the sole remaining case \(0\notin X\), \(|X|=4\),
\(a\notin X\), interpolate with \(\mu=1\).
The nonzero result factors as \(T=x(x-a)V_0\), \(\deg V_0\le2\).
Its last two conditions are
\[
 \int_0^a x(x-a)(x-\tau)V_0(x)\,dx=0,\qquad
 \int_0^a x(x-a)(x-\tau)xV_0(x)\,dx=0.
\]
The corresponding \(2\times2\) moment determinant (below) is
nonzero at every fixed ordered pair. Thus any nonzero solution
has degree two and is a multiple \(\ell V\) of a unique monic
quadratic. Hence \(P-\ell x(x-a)V\) vanishes at the four distinct
labels of \(X\), and has nonzero constant term. Therefore it has
degree four (\(\ell\ne1\)) and is exactly their hull up to scale.
The multiplier \(\ell\ne0\) because the interpolant was nonzero.

If \(0\in X\), then \(\mu=0\) follows from \(P(0)\ne0\).
If \(a\notin X\) and \(|X|\le4\), the monic hull of \(X\) violates
\(T(a)=0\). If \(a\in X\) and \(|X|\le3\), put
\(V_X=\prod_{\xi\in X\setminus\{0,a\}}(x-\xi)\). For every polynomial
\(U\) of degree at most \(4-|X|\), use \(T=x(x-a)V_X U\) in \((*)\).
The two primitive equations together allow every multiplier
through degree \(5-|X|\). This includes \((x-\tau)V_X\).
The resulting integral of \(x(x-a)((x-\tau)V_X)^2\) on \([0,a]\)
is strictly negative, contradiction.

It remains to check \(0,a\in X,\ |X|=4\). Write
\(X=\{0,a,\xi,\eta\}\), distinct and excluding \(\tau\), and use
its monic hull as \(T\). Now \(V=(x-\xi)(x-\eta)\) is the same
fixed monic quadratic from the left moment equations.
The first three nonzero, distinct, scalar-base labels of the
[cubic-line quotient](../dirk14-m4-rank-three-fifth-ingress/README.md)
must come from \(\{a,\tau,\xi,\eta\}\): the three unmasked head
rows at \(a,\xi,\eta\) already occur before \(i_a\), and the only
other available nonzero label is the possibly retained \(\tau\).
The separate \(h\)-mask contributes no scalar-base row. No
assumption on the relative chronology or numerical order of the
four labels is necessary. The third-law polynomial
\[
  Z(x,y,z)=z(x^2+y^2-4xy)+xy(x+y)
\]
would have to vanish for some such ordered triple. Every case is
excluded by the following exact quadratic norm census.

## 3. Exact scalar replay and the remaining pencil

Let \(W_j=J[x^{j+1}(x-a)(x-\tau)](a)\), \(j=0,\ldots,3\), and
\(\Delta=W_0W_2-W_1^2\). The quadratic \(V=x^2+u x+v_0\) has
\[
  u=(W_1W_2-W_0W_3)/\Delta,\qquad
  v_0=(W_1W_3-W_2^2)/\Delta.
\]
The replay uses the 30 distinct ordered \(D\)-root pairs at each
fully split place 1237 and 1361; all \(\Delta\)'s are units, with
products 1003 and 1096. In each quadratic quotient the two free
labels are \(r,-u-r\) with \(r^2=-ur-v_0\).
Reduce \(Z\) for all 12 triples (symmetry in its first two inputs)
to \(b_0+b_1r\). Its norm is \(b_0^2-u b_0b_1+v_0b_1^2\).
All 360 norms are units at each place, with products 597 and 13.
This holds even if the quadratic does not split at the place;
it is the determinant of multiplication. All coefficients and
fixed \(D\) roots are integral there after the checked
denominators, and all \(D\) roots remain distinct, so any
characteristic-zero zero would imply a zero norm at the place.
No unknown coefficient of the RK tableau is reduced.

In the \(|X|=4,0\notin X\) pencil that remains, the first three
nonzero distinct cubic-line labels belong to its four roots
and possibly \(\tau\); they obey \(Z=0\). There is also a
scale-free head ratio constraint. With the first two labels \(x,y\),
put \(U_{x,y}=J[X(X-x)(X-y)]\), where \(X\) is the integration
variable. The calibrated nonzero constant in the first primitive
implication of the cubic-line theorem gives each first-three
normalized head proportional to \(U_{x,y}\) there, with one
common proportionality, using the zero third diagonal. At
least two of these labels are ordinary head roots of the pencil
(outside \(\tau\)), where the stage head ratio is itself a common
nonzero scale times \(P\). Thus for the two such labels \(\xi,\eta\),
\[
     P(\xi)U_{x,y}(\eta)-P(\eta)U_{x,y}(\xi)=0.
\]
This is an additional exact necessary condition, not used in the
360-norm exclusion. It does not assume a nonzero projected
head at the possible \(\tau\) role.

    python3 -B replay.py
    lean -j1 PrefixQuadratic.lean
    sha256sum -c SHA256SUMS

Lean checks the cleared two-equation solution and norm identity,
not the tableau or the enumerated finite modular cases.
