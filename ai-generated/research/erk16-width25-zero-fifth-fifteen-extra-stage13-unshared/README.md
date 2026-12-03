# Stage thirteen is impossible when no earlier seed shares the extra clock

Consider the original strictly explicit width-25 ordinary order-sixteen
tableau with pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\) in rooted
grade (tree size minus one), actual zero fifth fit, and fifteen
reflected seed labels on fifteen singleton physical seed sites.
Let \(e\) be the unique nonseed/nonblind/nonterminal row, and
assume it is **nonorigin**. Work over a field with \(16!\ne0\)
and with the nonzero upper primitive of the
[nonorigin lower chronology theorem](../erk16-width25-zero-fifth-fifteen-nonorigin-extra-lower/README.md).
This includes characteristic zero and every paid characteristic
outside \(17,31,163,953,1327\). If no earlier seed shares the
numerical clock of \(e\), then **\(e\ne13\)**. Shared-clock
positions are not covered by this lemma.

## 1. A rank-three moment bound from the two genuinely paid defects

If \(e=13\), all eight literal blind rows precede \(e\) by
the pinned lower chronology. The original origin and exactly
three other original singleton seed rows exhaust the rest of
the physical prefix. Let \(r_1,r_2,r_3\) be the forward
clocks of those seed rows divided by \(u=c_e\ne0\).
They are distinct and nonzero by actual seed-label distinctness.
They are different from \(1\) by the no-shared hypothesis.

The
[original singleton seed profile](../erk16-width25-zero-fifth-fifteen-singleton-extra/README.md)
is \(w_i=Q(y_i)\) at the seed sites, where \(w\) spans the
true \(F_7\) seed read. Put \(q(X)=Q(1-uX)\) and \(q_j=q(r_j)\);
these are the actual \(w\)-reads and may individually vanish.
The
[zero-fit structure](../erk16-width25-single-step-zero-fit-seven-seeds/README.md)
gives \(F_8=\mathcal H+\operatorname{span}(w,Cw)\)
and \(F_6\subset\mathcal H\) for the literal blind carrier
\(\mathcal H\). Thus all monomial primitive defects up to grade
six vanish at those three seed rows, and up to grade eight at
\(e\), since \(w_e=0\) as well.

Let \(\ell\) be the blind functional with kernel
\(U=F_7\cap\mathcal H\), and let \(\tau_e\ell\) be the
actual extra row's nonzero blind restriction. Its nonzero
coefficient and the common \(F_5\) kernel of
\(\ell,\ell C,\ell C^2\) are earned by the pinned lower theorem.
Any earlier seed row annihilates \(F_5\) on blind inputs by
\(A F_5\subset F_6\). Consequently its actual blind tap on
\(e_g\) is \(\tau_e\ell(e_g)P_j(c_g/u)\), with
\(P_j(X)=a_j+b_j X+z_j X^2\).
Choose dual-moment axes in \(F_6\) and \(U\) respectively:
one has \(\ell C^2=1,\ell=\ell C=0\), the other
\(\ell C=1,\ell=\ell C^2=0\).
Their advances belong to \(F_7\) and \(F_8\) respectively.
The genuine seed reads therefore give
\[
                         z_j=z\,q_j,\qquad
                         b_j=(b_0+b_1 r_j)q_j
\]
with common coefficients. This uses no division by \(q_j\).

Set \(W=X\prod_{j=1}^3(X-r_j)\) and use \(f=Wg\) for any
\(\deg g\le3\), so \(\deg f\le7\). All earlier actual seed
tap terms vanish at both the extra row and all three provider
rows, since \(f\) and \(P_jf\) vanish at the origin and those
three seeds. The extra's blind moment agrees with its true
integral for anchored tests through degree seven. On \(P_j f\),
which has degree at most nine, its only possible higher
moment errors are two common scalars times
\([X^8](P_jf)=b_j[X^7]f+z_j[X^6]f\) and
\([X^9](P_jf)=z_j[X^7]f\).
At the provider row itself the only possible nonzero
monomial errors are from input exponents six and seven,
whose literal defects belong to \(F_7\) and \(F_8\)
respectively. After dividing a row expression by the
appropriate powers of \(u\), these errors are \(q_j\)
times a constant and an affine function of \(r_j\).
Combining the true identities therefore gives
\[
        I_{r_j}(Wg)=a_j I_1(Wg)+q_j B_0(g)+r_jq_j B_1(g),
                    \qquad j=1,2,3,                         \tag{1}
\]
where \(I_h\) is the coefficientwise integral from zero to \(h\),
and \(B_0,B_1\) are common linear functionals of \(g\).
This step does not set either higher blind moment to zero.

## 2. The distinct endpoint makes the map injective

By (1), the linear map
\[
              g\longmapsto
                 (I_1(Wg),I_{r_1}(Wg),I_{r_2}(Wg),I_{r_3}(Wg))
\]
from polynomials of degree at most three has rank at most
three: its values lie in the span of the three fixed columns
with coefficients \(I_1(Wg),B_0(g),B_1(g)\).
On the other hand it is injective. If its output is zero,
the primitive \(T(X)=I_X(Wg)\) has degree at most eight.
At \(0,r_1,r_2,r_3\) both \(T\) and its ordinary derivative
vanish, so these are four distinct double roots. It also
vanishes at the distinct point 1. Nine roots counted
with multiplicity force \(T=0\). Then \(Wg=T'=0\)
implies \(g=0\), since \(W\) is nonzero over the field.
The derivative and primitive identities use only the
integers through eight as units. Thus this map
has rank four, contradiction.

The contradiction does not use an ordering of numerical
abscissae. The shared endpoint would duplicate a row of
the map and is deliberately outside the argument.
