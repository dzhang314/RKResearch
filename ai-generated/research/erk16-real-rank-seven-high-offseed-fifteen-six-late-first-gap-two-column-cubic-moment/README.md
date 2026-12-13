# A centered cubic condition from the two original columns

**Result.** In the remaining mixed-localized real ERK16 width-26
first late-seed gap, the monic cubic of the three seed clocks
strictly between the latest supported silent stage and the original
supported living stage obeys a new centered moment condition.
This is a necessary condition only; the six-late case remains open.

Use the [original rank-one fourth-surplus fifteen-seed chart](https://github.com/dzhang314/RKResearch/blob/6450de44a82c8b7f442b0779e356a3ff33935c7c/ai-generated/research/erk16-real-rank-seven-high-offseed-fifteen-mixed-divided-one-live-rank-one-fourth/README.md):
strictly explicit order 16, \(f_8=10\), first reflected seed zero,
actual \(P=L_6=E_8^\perp\) of rank seven, and fifteen distinct
original quadratic seed clocks. There are four original living
offseed sites with the literal living origin outside support.
Let \(p\) be the unique supported living stage at the proper clock
\(\xi\), physically last nonunit living site, and let \(i_a\) be
the other proper living offseed stage at \(a\). Their [original
ordering](https://github.com/dzhang314/RKResearch/blob/6450de44a82c8b7f442b0779e356a3ff33935c7c/ai-generated/research/erk16-real-rank-seven-high-offseed-fifteen-four-live-living-origin-physical-order/README.md) has \(i_a<p\), and the fixed simple
Lobatto hull gives \(a,\xi\in(0,1)\). Write \(t\) for the last of
the two supported silent stages. Exactly six original seeds follow
\(t\), and \(t<i_a<s_1\), where \(s_1\) is the first of those six.

## Actual three-seed ingress

The [last-nonunit original column lemma](https://github.com/dzhang314/RKResearch/blob/6450de44a82c8b7f442b0779e356a3ff33935c7c/ai-generated/research/erk16-real-rank-seven-last-nonunit-offseed-three-late-seeds/README.md) applies
here, not to a compressed or corrected tableau. At surplus grade
four the paid low bands are \(L_1=D_1,L_2=D_2,L_3=D_3\);
the first two actual reverse advances and the reflected primitives
used by that lemma are therefore available on the original
tableau. The fifteen original seed clocks are distinct.
It gives exactly three original seeds strictly after \(p\), the
first of them at clock \(\xi\). Its §4 already excludes the entire
genuinely divided form, because that form forbids a seed at
\(\xi\); this is not a new exclusion. Continue with the actual
mixed-localized form.

Let \(I\) be the six seeds after \(t\), \(K\subset I\) the
three after \(p\), and \(I_-=I\setminus K\) the three between
\(t,p\). For a set \(S\) of actual seed stages let
\(D_S(X)=\prod_{i\in S}(X-c_i)\). In the strict gap the possible
original seeded inputs to the transpose at \(i_a\) are exactly
among \(I\) (any missing physical tap is initially allowed zero);
at \(p\) they are exactly among \(K\). Here \(N=A^{\mathsf T}\)
and \(d_i\ne0\) at each seed.

The [five actual reverse rows](https://github.com/dzhang314/RKResearch/blob/6450de44a82c8b7f442b0779e356a3ff33935c7c/ai-generated/research/erk16-real-rank-seven-high-offseed-fifteen-six-late-last-nonunit-seeded-or-silent-excluded/README.md)
\(NC^k\mathbf d\in P\), \(0\le k\le4\), vanish at the literal
offseed, offsupport coordinate \(i_a\), since \(P=D_6+\mathbb R
\mathbf h\). The two actual rows \(N\mathbf d,NC\mathbf d\)
belong to \(L_2,L_3\) respectively, both seed-supported; thus
they vanish at \(p\) even though \(p\) is supported by \(\mathbf h\).
The top-coefficient identities for six and three distinct nodes
give respectively
\[
 d_iA_{i,i_a}=\theta/D_I'(c_i)\quad (i\in I),\qquad
 d_iA_{i,p}=\lambda/D_K'(c_i)\quad (i\in K).
\]
With \(Y=1-C\), the actual definition
\(d=2N(Yb)-Y^2b\) gives \(N(Yb)_p=b_p(1-\xi)^2/2\ne0\).
Only seeds in \(K\) can contribute here: strictness removes earlier
stages, later silent sites have zero ordinary weight, and the
original unit terminal is masked. If \(\lambda=0\) all those seed
taps vanish, a contradiction. No condition on \(\theta\) is
required for the comparison below.

## Compare two truly available transpose ports

For any polynomial \(F\) of degree at most one, put
\(g_F=(1-X)(X-\xi)F\). By the
[actual reflected primitive grades](https://github.com/dzhang314/RKResearch/blob/6450de44a82c8b7f442b0779e356a3ff33935c7c/ai-generated/research/erk16-paid-physical-weak-ingress/README.md), the discrepancy
of \(D_{I_-}g_F\), degree at most six, is in \(L_6=P\) and hence
zero at \(i_a\). The discrepancy of \(g_F\), degree at most three,
is in \(L_3=D_3\) and hence zero at \(p\) since \(d_p=0\).
Both statements are for the original transpose, with primitive
\(\int_{c_j}^1\); no claim is made that a degree-six discrepancy
vanishes at the supported column \(p\).

At \(i_a\) the factor \(1-X\) kills the later unit terminal,
\(X-\xi\) kills the supported living donor \(p\), and \(D_{I_-}\)
kills all three before-\(p\) seed terms. The earlier living
origin is absent by strictness and silent terms have weight
zero. At \(p\) the only surviving possible donors are also \(K\).
A \(K\)-seed at clock one would simply be masked in both ports.
Every \(K\)-node satisfies
\(D_I'(c_i)=D_{I_-}(c_i)D_K'(c_i)\) with nonzero factors, from
the distinct actual seed clocks. Taking the two literal reads
therefore gives the cross-multiplied relation
\[
 \lambda b_{i_a}\int_a^1 (1-X)(X-\xi)D_{I_-}(X)F(X)\,dX
 =
 \theta b_p\int_\xi^1 (1-X)(X-\xi)F(X)\,dX .
\tag{*}
\]
It follows directly by multiplying each \(K\)-term in the first
read by \(\lambda\) and each in the second by \(\theta\).
There is no division by \(\theta\), \(1-c_i\) or \(X-\xi\) at
any donor.

Let \(m=(1+\xi)/2\) and \(F=X-m\). The right integral in (*)
is zero by reflection about \(m\). Since \(\lambda b_{i_a}\ne0\),
\[
 \boxed{\int_a^1 (1-X)(X-\xi)(X-m)D_{I_-}(X)\,dX=0.}
\]
For \(F=1\), the same pair of ports records the scale ratio:
the right integral then is \((1-\xi)^3/6>0\). This is an
original datum linking the six-order read to the three-seed
port, not a determination of their clock values.

The boxed condition is not an identity of the fixed Lobatto pair.
On monic cubics its coefficient-direction functional is nonzero:
in the direction \((X-\xi)(X-m)\), a polynomial of degree two,
its value is the strictly positive
\(\int_a^1(1-X)(X-\xi)^2(X-m)^2\,dX\).
Indeed \(0<a<1\), and the integrand is positive inside that
interval away from finitely many roots. Small perturbations in
that direction preserve distinct real roots of any simple
real-rooted cubic and can avoid the finitely many excluded
clocks. This shows the condition constrains the actual additional
three seed clocks rather than following from the numerical
Lobatto pair alone. It does not prove incompatibility with their
other original conditions, nonvanishing of the six-node \(R_0\)
divided difference, or any improvement to the stage bound.
