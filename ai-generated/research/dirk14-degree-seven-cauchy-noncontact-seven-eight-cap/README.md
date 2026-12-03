# Two real Jacobi noncontacts exclude the seven/eight-off concentrated-print fold

This is a separate obstruction for a **specified family** of
twelve-old/eight-new degree-seven decoder folds. It concerns
seven or eight different numerical off labels. All their whole
new pools are nonzero; individual signs and zeros are allowed.
It is not a general width-\(20\) lower bound.

Assume the [literal degree-seven fold and rooted transfers](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md).
There are five distinct measured old labels, including \(X=1\)
in \(X=1-c\), with hull \(B\) and all old weights supported there.
The measured rows are individually pure through size seven.
Write \(D\) for the actual degree-seven scalar decoder with
kernel \(F_6\),
\(h=A_oc^2-c^3/3,\ d=c^3h,\ \rho=A_oc^6-c^7/7\).
Assume the literal \(D(d),D(cd),D(c^2d)\) span \(BP_2\).
The only nonzero measured \(\rho\) is at \(s\); \(\Delta\)
denotes \(A_od-\mu\rho\), with \(\mu\) chosen by its actual
value at \(s\), and vanishes at all five measured sites.
Assume \(D(\Delta)\) is independent of \(D(d),D(cd)\).
Here and below every indicated polynomial space is evaluated
on the original physical rows, without identifying repeated
clock profiles.

Define \(J_n\) to be the monic shifted Jacobi polynomial
for the positive weight \(X(1-X)\) on \([0,1]\).
The two additional real hypotheses are:
\[
 \frac{B(X)}{X-1}\ne J_4(X);\qquad
 \text{some measured zero-print label }a_0\ne1
                      \text{ is not a root of }J_6 .
\]
A measured zero-print label in the second condition means
\(\rho(a_0)=0\); \(\Delta(a_0)=0\) already holds by assumption.
No sign or interval restriction is put on \(a_0\) itself.

## Dimension and the first Jacobi contact

With \(W_j=Z_j^\perp\), the original grades give
\(BP_j\subset Z_{j+6}\) for \(j\ge3\) and
\(XW_{j+1},MW_{j+1}\subset W_j\) for \(j\ge8\),
where \(M\) is the actual \(N^\top\) in reverse physical
order. The true weighted primitive defects
\(D_j=M(wX^j)-wX^{j+1}/(j+1)\) belong to \(W_{13-j}\)
for \(0\le j\le5\). The original size-eight residuals
\(\Gamma=Z(\rho)\), \(\Xi=Z(\Delta)\) and both of their
\(X\)-pads belong to \(Z_8,Z_9\), respectively. The actual
\(BP_1\) is already in \(Z_8\), from the literal zero new
parts of \(d,cd\). The actual size-eight printed moments
are paid against \(P_6(X)\), using sizes \(8,\ldots,14\).

By the first Jacobi noncontact, \(wX\notin W_9\).
Indeed pairing \(wX\) with \(B P_3\subset Z_9\) gives
the true integrals of \(X B\) against \(P_3\), from
ordinary scalar degree thirteen and the old zeros of \(B\).
If all vanished, the monic quartic \(B/(X-1)\) would
be orthogonal to \(P_3\) for \(X(1-X)\), hence \(J_4\)
by the positive square of the difference. Every consecutive
flag equality from \(W_8\) through \(W_{12}\) is therefore
impossible: the common space contains \(D_1,D_2\)
and is \(X,M\)-invariant. The
[causal quotient](../dirk14-causal-clock-quotient-strict-flag/README.md),
applied to \(w\) rather than the constant vector, forces
\(wX\) into that space, a contradiction. This argument does
not require dividing by any individual weight. Also
\(W_{11}\ne0\), because \(D_1=D_2=0\) would force
incompatible self taps \(X_i/2,X_i/3\) at the first
index \(i\) for which \(w_iX_i\ne0\).

The actual \(\Gamma,\Xi\) are independent modulo the
physical \(BP_1\) evaluations. If
\(a\Gamma+b\Xi=B R_1\), \(R_1\in P_1\), then
\[
             S=aD(\rho)+bD(\Delta)+B R_1
\]
has degree at most seven and equals the true combined
full print at every weighted physical row. All old
weights are at measured copies, where \(BR_1=0\).
By the original \(P_6\) print moments and scalar order,
\(\int S P_6=0\). Since \(S(1)=0\),
\(S=(X-1)Q_6\), and the integral against \(Q_6\)
forces \(S=0\) by strict sign on \((0,1)\). The live
old print at \(s\) then gives \(a=0\); independence
of \(D(\Delta)\) modulo \(BP_1\) gives \(b=0\).
This establishes \(\dim W_8\le4\).

The actual \(BP_3\) evaluates with rank four since
there are at least seven distinct off labels. Thus
\(\dim W_9\le4\), and equality would force
\(W_8=W_9\), already impossible. The strictly
descending dimensions are therefore
\[
        (\dim W_8,\dim W_9,\dim W_{10},\dim W_{11},
                       \dim W_{12})=(4,3,2,1,0).
\]
In particular \(D_0=D_1=0\). The first live physical
reverse row is at \(X=0\) by its actual two scalar self
equations. Set \(L\) to be the mask vanishing on the
whole physical prefix up to and including that row.
Both shifts preserve \(L\) and \(D_1,D_2\in L\).
The first live proper row gives \(D_2\ne0\).
The same strict descent applies to masked flags.

## Sole physical origin and the second Jacobi contact

If the numerical origin has only one physical new copy,
the mask removes that coordinate. There are seven other
physical rows, at least six distinct off proper labels.
On them \(BP_4\) has rank five; its annihilator has
dimension two. Hence \(W_{10}\cap L\) fills that
annihilator, by strictness and \(D_2\ne0\).
Both \(\Gamma,X\Gamma\) annihilate it. Consequently
on these seven proper physical rows
\(\Gamma=B R_4\) and \(X\Gamma=B V_4\), with
\(\deg R_4,\deg V_4\le4\). On at least six true off
proper labels \(XR_4-V_4=0\); its degree is at most
five, so \(R_4\in P_3\). The identical argument
applies to \(\Xi\). This uses the original raw shift
and never assumes equality at copies before a
polynomial evaluation is earned.

The two resulting proper residuals must still be
independent modulo \(BP_1\). Otherwise construct
the same degree-at-most-seven \(S\) as above. It
now agrees with the true print only away from
the possibly exceptional new origin. The original
moments with \(X,\ldots,X^6\) kill that coordinate.
Writing \(S=(X-1)Q_6\) gives
\(\int X(1-X)Q_6 P_5=0\), so \(Q_6\) is a scalar
multiple of \(J_6\). But \(S\) also vanishes at
the measured \(a_0\), by its actual zero prints.
The second Jacobi noncontact forces that multiple
zero; the live old value and the decoder
independence again give \(a=b=0\).
Thus the actual four rows \(BP_1,\Gamma,\Xi\)
span proper \(BP_3\). It follows that
\(\dim(W_8\cap L)\le3\), while strict descent
from \(W_{11}\cap L\) gives
\(\dim(W_9\cap L)\ge3\). Equality of the two flags
is impossible. This handles eight numerical off
labels, as well as the un-repeated-origin part
of seven off labels, with or without shared clocks.

## One actual origin return, including a zero individual weight

The only possible repetition of the origin has seven
off numerical labels, no shared label, and one pair
at the origin. Put \(H=D_2\). It spans \(W_{11}\)
and its proper part is nonzero. Its off pool vector,
multiplied by \(B\), annihilates \(P_5\) on exactly
seven labels and hence is a nonzero highest cofactor,
live at every label. At the first live origin \(H=0\)
by the mask. If the other origin preceded that first
live row, its weight and all prior weights would
be zero, so its \(H\) would also vanish, impossible.
Thus the first copy is first physically and has
nonzero weight; the actual returned origin has
nonzero \(H\). It cannot occur until at least two
proper clocks precede it: with at most one nonzero
donor, the true \(D_1=0\) would kill that tap
in \(D_2\). All six proper rows are individually
live and their numerical labels distinct.

The clock pads of \(H\) are independent up to
degree three and the established dimensions give
\(W_{11-j}=HP_j\) for \(0\le j\le3\).
If the returned origin weight is zero, a lower
triangular raw change suffices **only for the
local linear equations about to be used**.
On the ordered origin coordinates use
\(\begin{pmatrix}a&0\\1-a&1\end{pmatrix}\) with \(a\ne0\)
and \((1-a)w_{\rm first}+w_{\rm return}\ne0\), and
the identity elsewhere. Call it \(U\).
It commutes with \(X\), preserves each numerical
pool, and \(UH=H\) since \(H_{\rm first}=0\).
The lower matrix \(UMU^{-1}\) and weights \(Uw\)
satisfy all six scalar and three marked raw equations
by multiplying them by \(U\). Thus they can be
normalized by individually live weights. This
does not claim that a similarity preserves all
rooted-tree conditions.

After this harmless normalization (or directly if
all weights live), the resulting lower operator
\(\widehat A\) and \(q=H/w\) satisfy the following
actual local equations, with the same clocks:
\[
  \widehat A X^j=X^{j+1}/(j+1)+qT_j(X),\quad 0\le j\le5,
 \qquad
  \widehat A(X^j q)=qR_j(X),\quad 0\le j\le2 .
\]
Here \(T_0=T_1=0,\ T_2=1,\ \deg T_j\le j-2\)
and \(\deg R_j\le j+1\), by the actual grades.
The origin return is genuinely nonflat. The first
proper height is \(X^3/6\ne0\), and the first four
proper heights before return are live (also by the
nonzero off cofactor). The following are exactly
the premises of the **local** calculations in the
cited different fold, not its old restore premise:

| Number of proper clocks before second origin | Literal local calculation |
| --- | --- |
| Two | [Earliest return](../dirk14-eight-old-diffuse-d2-origin-return-cap/README.md): the two original sixth-row marked residuals have nonzero guarded resultant, including the original polar third row. |
| Three | [Three-before-return](../dirk14-eight-old-diffuse-d2-three-before-return-cap/README.md): its two real origin contacts force a propagated proper monomial of degree \(1,2,3\). |
| Four | [Four-before-return](../dirk14-eight-old-diffuse-d2-four-before-return-cap/README.md): its two nonmonomial quotient cases are excluded; degrees \(1,2,3\) propagate, and degree \(4\) fails the two original first-three/four scalar hulls. |
| At least five | [Separated fifth](../dirk14-eight-old-diffuse-d2-separated-five-cap/README.md): the regular fifth determinant forces collision, and the complementary monomial of degree \(1,2,3\) propagates, with both later origin inputs killed by the \(Xh,X^2h\) marks. |

The referenced monomial branches need a separate
positive test at this different degree. For \(q=\ell X^m\)
on every proper clock, \(m\le3\), use
\[
         P(X)=X B(X)^2/(X-1)\ \in BP_5\subset Z_{11}.
\]
The division is exact as a polynomial since \(1\) is
measured. It kills both origin coordinates, and
\(H^\top P=0\). On the proper coordinates it gives
\(\ell\sum_i w_i X_i^m P(X_i)
 =\ell\int_0^1 X^{m+1}(X-1)(B/(X-1))^2\,dX\).
All old measured values vanish, and the degree \(10+m\)
is at most thirteen. The nonzero \(\ell\) times that
strict negative integral is a contradiction. This
uses the original scalar rule, which is unchanged by
the pool-preserving normalization. No old donor
estimate from the different fold is imported.

## Application and exact replay

For the same-clock Cauchy old bank with \(r=1/20\)
and actual second clean \(u\in(.08,.12)\) satisfying
\(-100u^3+87u^2-27u+2=0\), the old zero-print labels
\(1-\lambda,1-\lambda u\) are distinct, and its
live print is at \(1-\lambda r\). A \(J_4\) hull
would force \(r\) to be a ratio of reflected roots
of \(J_4\); both zero sites being \(J_6\) roots
would force \(u\) to be such a ratio for \(J_6\).
Both are strictly excluded by rational Sturm
isolation and exact disjoint ratio enclosures.
This application assumes the old live decoder
and print hypotheses above; it does not fix the
dilation or the final clean site inside that frame.

The replay checks the Jacobi orthogonality and ratio
bounds, both raw shear identities, and the reduced
degree positive test. The written proof supplies
the general flag implications. No compiler is used.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
