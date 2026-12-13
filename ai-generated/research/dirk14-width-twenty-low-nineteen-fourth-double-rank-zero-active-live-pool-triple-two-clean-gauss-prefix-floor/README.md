# First-clean prefix floor in the fixed Gauss live-pool triple

**Scope.** Use the original real ordinary width-twenty
DIRK14 tableau with \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), strict cyclic support \(R=\operatorname{supp}\xi\),
hidden cubic, and a true affine \(M_2\) zero at a live-signed-pool
triple of clock \(\rho\). Use the two ordinary exterior cleans
\(a,t\), with the literal unweighted exterior ghost.
The remaining physical order has the two unweighted pole peers
\(i,j\) before \(a<t<\omega\), where \(\omega\) is the unique
ordinarily weighted pole. We prove that the original actual
\(A_{aa}\ne0\) and that physical \(a\) cannot be before stage nine.
At stage nine there are two explicit necessary patterns below;
neither is claimed excluded.

## 1. Actual Gauss profile and nonzero first-clean diagonal

The [census, §§1–4](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md)
gives thirteen distinct off-pole singleton \(R\) clocks.
The source of the original literal zero is the true
\(C(2)\) of the
[common hidden flags, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md#1-common-hidden-cubic-and-raw-versus-pool-bounds):
\(c_1=A_{11}\) and \(A_{11}c_1=c_1^2/2\) imply
\(c_1=A_{11}=0\). The whole first row is therefore zero.
Its positive-grade rooted values and their exact scalar
models vanish, hence also all pure values. Denote this
unweighted exterior ghost by \(O\), distinct from the
nonfirst unweighted exterior raw \(s\).
The actual nonzero cubic spans \(K_0=\mathbb R e_s\subset F_3\).
At the first nonzero original clock \(d\), \(C(2)\) gives
diagonal \(d/2\) and cubic \(d^3/6\ne0\). Thus \(s\) is
the first actual proper row, earlier than \(a\).
At both exterior cleans, the true pure spaces through
\(F_7\) vanish by the original grade-six pairing
against their actual \(E_7\) axes and the clock step
\(F_7=F_6+CF_6\).

The [two-clean fixed Gauss profile, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-reverse-complete/README.md#1-actual-gauss-profile-and-reverse-moment-budgets)
pays distinct proper \(a,t,\rho\), with a monic quartic
\(P\) complementary to their three roots in shifted
\(L_7\), and a true \(v\in F_4\) equal to \(P(c)\)
on off-pole \(R\). In particular \(P(0),P(a),P(\rho)\ne0\).
Clear the true \(s\) entry of \(M=P(c)-v\) using \(e_s\).
The grade-six input \(C(C-\rho I)M\) is supported only
at \(a,t\): the literal origin and all three poles are
killed by the factors, the off-pole \(R\) entries cancel,
and the actual \(s\) entry is zero. At actual \(a\), its
grade-seven advance has no pure error, and \(t\) is later.
With \(Q=(X-\rho)P\) the resulting exact equation is
\[
               aQ(a)A_{aa}=\int_0^a X Q(X)\,dX .
\tag{1}
\]
The factor \(aQ(a)\ne0\), and \(Q\) is the monic quintic
complementary to \(a,t\) in the seven shifted Gauss roots.

When \(a\ne1/2\), use the noncentral degree-six Eisenstein
Gauss polynomial of the same parent. An automorphism of
its rational splitting field can send \(a\) to the smallest
of all seven shifted Gauss roots. The transformed
monic \(Q\) then has all five roots strictly above \(a\).
Thus \(XQ(X)\) is strictly negative on \((0,a)\);
the rational scalar identity of a zero integral would
contradict that sign. No coefficient of the real tableau
is conjugated.

When \(a=1/2\), put \(u=2t-1\ne0\). With
\(Y=2X-1\), the centered monic quintic is
\[
 q(Y)=2^5Q((Y+1)/2)
       =\frac{Y^6-S_1Y^4+S_2Y^2-S_3}{Y-u},\qquad
 S_1=\frac{21}{13},\quad S_2=\frac{105}{143},\quad S_3=\frac{35}{429}.
\]
A zero integral in (1) would give
\(0=2^{-7}\int_0^1(1-y)q(-y)\,dy\).
The simultaneous sign automorphism proved in §3 of the
two-clean parent sends \(q(Y)\) to \(-q(-Y)\); thus the
same weighted integral of \(q(y)\) would vanish.
The even part of \(q\) is
\[
       u\left[Y^4+(u^2-S_1)Y^2+(u^4-S_1u^2+S_2)\right].
\]
The two integrals therefore imply a nonzero rational
quadratic equation in \(\tau=u^2\) after dividing by the
nonzero \(u\): its leading coefficient is
\(\int_0^1(1-y)\,dy=1/2\). But \(\tau\) has degree three
by the Eisenstein degree of \(u\). Contradiction.
This proves \(A_{aa}\ne0\) in every fixed Gauss role,
without asserting its sign.

## 2. The true inclusive order-seven prefix and the rank obstruction

Let \(I\) be the actual physical prefix including \(a\).
Set \(\widehat A=A_{I,I}/a\) and
\(\widehat b_k=A_{ak}/a\) for \(k\in I\).
The numerical \(a\ne0\) normalization is legal, and this
is a lower triangular stiffly accurate tableau with last
clock one. For every tree of size \(n\le7\), its original
stage column has grade \(n-1\) and true advance at \(a\)
equal to \(a^n\) divided by its tree factorial, since the
advance error is in \(F_n\subset F_7\). Lower triangularity
makes this a read on \(I\), including the actual diagonal.
Restriction preserves the stage columns by induction on
the rooted recursion; scaling divides them by \(a^{n-1}\).
Hence the inclusive normalized prefix satisfies every
rooted order-seven condition. This uses the same method as
the [inclusive prefix proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-inclusive-prefix-floor/README.md),
not its physical double-pole assumptions.

The actual covector
\(D'_1=\widehat A^\mathsf T\widehat b-(I-\widehat C)\widehat b\)
annihilates \(\widehat E_5\): on each rooted grade-at-most-five
column with scalar model \(p\), both pairings have grade at
most six, and \(\int_0^1 Jp=\int_0^1(1-x)p(x)\,dx\).
The terminal coordinate is
\(D'_1(a)=(A_{aa}/a)^2\ne0\) by stiff accuracy, lower
triangularity and terminal clock one. Thus the inclusive
original \(E_5\) restriction (equivalently its normalized
rank) is not full. Independently,
\(\widehat b_s=0\) since \(Ae_s\in F_4\) vanishes at the
clean \(a\). Keeping \(s\) in the true tableau is essential;
we separate that physical coordinate only for rank and
quadrature-support counting.

After separating \(s\), both unweighted peers \(i,j\) at
\(\rho\) are present, and the weighted pole \(\omega\) is
absent. The three possible repeated numerical classes are
exactly: this pair at \(\rho\); \(O\) with a possible off-pole
\(R\) origin at zero; \(a\) with a possible off-pole \(R\)
peer at its numerical clock. The last two are optional
pairs. No class can have size larger than two here,
because the other included \(R\) raws are singleton at
distinct off-pole clocks. Possible coincidences with \(s\)
were separated. On each repeated class the true \(v\)
has unequal values. This holds at zero and \(a\) by
\(P(0),P(a)\ne0\). For the pole pair, write
\(S=\xi_i+\xi_j+\xi_\omega\ne0\). The genuine signed first
and square moments of \(v-P(\rho)\) at the pole, and
\(v_\omega=0\), give
\[
        \xi_i v_i+\xi_j v_j=S P(\rho),\qquad
        \xi_i v_i^2+\xi_j v_j^2=S P(\rho)^2 .
\]
If \(v_i=v_j=w\), the first left-hand side is nonzero, so
dividing the second equality by the first gives \(w=P(\rho)\).
The first then gives \(\xi_i+\xi_j=S\), contrary to
\(\xi_\omega\ne0\). No ordinary signed-weight identification
has been used.

The true \(F_5=\mathbb R e_s+v\mathcal P_1(C)\).
If there are at most six distinct labels after separating
\(s\), polynomials through degree five fill the actual
constant-on-clock trace. If at most two classes repeat,
the \(v,Cv\) differences fill those classes, because at
each repeated clock \(d\) their difference row is
\(\Delta v_d(1,d)\) with \(\Delta v_d\ne0\), and distinct
repeated labels give independent rows. Restoring the free
\(s\) coordinate makes the actual \(E_5\) restriction full,
which is impossible by \(D'_1(a)\ne0\).

If physical \(a\le8\), there are at most seven raws after
separating \(s\) and at least the one pole repeat. Thus if
at most two classes repeat, there are at most six labels
and the preceding rank contradiction applies. If three
classes repeat, there are at most four numerical labels
in the original quadrature support candidates (after
discarding the zero *weight* at \(s\)). This set includes
the actual numerical endpoint labels \(0,1\) after scale.
The polynomial \(X(1-X)\) times the squared factors at
all other candidate labels has degree at most six, vanishes
at every candidate, and is nonnegative with positive
integral on \([0,1]\). This contradicts the genuine
degree-six scalar quadrature of the inclusive order-seven
prefix, without any assumption on signs of its weights.
Therefore physical \(a\ge9\).

## 3. The two open stage-nine patterns

There are now exactly eight actual raws after separating
\(s\). Exactly two repeated classes would leave six labels
and full \(E_5\), impossible. One or three repeats remain.

* **Only the pole pair repeats.** The seven distinct
  clocks after separating \(s\) have hull
  \(\Omega(X)=X(X-a)(X-\rho)W_4(X)\), where \(W_4\) is the
  monic hull of the four actual off-pole \(R\) clocks in
  this prefix. There are no \(R\)-origin or \(R\)-at-\(a\)
  repeats in this leaf. The scalar restriction has rank
  six and \(v\) adds the pole difference, so the deficient
  \(E_5\) crop after separating \(s\) has rank exactly
  seven. Its constant-on-clock part is just the scalar
  degree-five restriction. The vector \((C-\rho I)v\) has
  zero difference at the only repeat, so on these seven
  labels it must be scalar through degree five. Subtract
  \((X-\rho)P\); the remaining evaluations are only
  \(\rho P(0)\) at \(0\) and \(-(a-\rho)P(a)\) at \(a\).
  The Lagrange degree-six coefficient of the remainder is
  zero, hence
  \[
                             \frac{P(0)}{W_4(0)}
                                =\frac{P(a)}{W_4(a)} .
  \]
  Both denominators are nonzero by the actual distinct
  labels. This is a necessary condition, not an exclusion.

* **All three classes repeat.** These are the physical raw
  pairs at \(0,a,\rho\) and two further off-pole \(R\)
  singleton labels. There are five normalized quadrature
  candidates \(0,1\) and three distinct other labels
  (one is \(\rho/a\)); \(s\) has zero weight.
  Each of the three nonendpoint ordinary pools is nonzero:
  otherwise omitting that zero-pool label would give the
  just-excluded degree-six positive-square test with at
  most four candidates including both endpoints.
  At least for the actual pole pair, there is a further
  signed guard. The true \(z_\rho\in F_6\) is supported on
  \(i,j\) and orthogonal to \(\xi\); \(A z_\rho\in F_7\)
  vanishes at \(a\). Its two true equations give
  \(A_{a,i}/\xi_i=A_{a,j}/\xi_j\). Since the ordinary
  \(\rho/a\) pool is nonzero, \(\xi_i+\xi_j\ne0\).
  With \(B_3\) the hull of the three nonendpoint normalized
  labels, the paid quadrature gives
  \(\int_0^1 X(1-X)B_3(X)\,r(X)\,dX=0\) only for
  \(\deg r\le1\). This gives at least two interior
  sign-changing roots, not three. It does not impose a
  five-node Lobatto rule or force \(\rho/a\) to be interior.

For the last caution even the scalar condition allows an
external node: on \([-1,1]\), for weight \(1-y^2\), the
monic cubic \(y^3-3y/7+2(y^2-1/5)\) is orthogonal to
degree one, has two interior sign-changing roots, and
has a third root below \(-1\) by its positive value at
\(-1\). The interpolatory quadrature with these roots
and the endpoints is exact through degree six, by
division by the degree-five nodal polynomial and the
stated orthogonality. This is a scalar illustration, not
a candidate rooted-order tableau.

No numerical replay or new unrestricted stage bound is
claimed, and no stage-nine leaf is excluded outright.
