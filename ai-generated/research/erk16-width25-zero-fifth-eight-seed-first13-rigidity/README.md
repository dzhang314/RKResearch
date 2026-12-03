# At the earliest first output, all blind stages precede the second silent provider

Consider an original strictly explicit width-25 tableau of ordinary order
sixteen, with actual pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
zero fifth fit and exactly eight numerical labels of the reflected
quadratic seed. Work in characteristic zero or \(103\). Use the
order-preserving
[eight-seed normalization](../erk16-width25-zero-fifth-eight-seed-normalization/README.md),
and assume the normalized
[nonzero common blind tap alternative](../erk16-width25-zero-fifth-eight-seed-suffix/README.md).
If the first nonorigin output is at its earliest possible physical
position, stage **13**, the second and third earlier internal
zero-output seed rows are precisely physical stages **11 and 12**.
Moreover, all three earlier internal seed rows supply nonzero direct
taps into stage 13. This is a chronology restriction on the normalized
live-blind branch only; neither the zero-blind branch nor first output
after stage 13 is excluded.

## 1. The actual three-row equations

The [first-output timing proof](../erk16-width25-zero-fifth-eight-seed-live-first-output/README.md)
puts all eight physical blind stages and at least three distinct
internal zero-output stages before the first nonorigin output. At
stage 13 the twelve predecessor slots are exhausted by those eleven
stages and the original origin. In particular the original origin's
zero-output mate is not present in this prefix. Each internal
numerical label has exactly one zero-output copy, so the three earlier
internal seed clocks are distinct. Let \(u\ne0\) be the forward clock
of output 13, and let \(r_1,r_2,r_3\) be those three clocks divided
by \(u\), in strict physical order. One of the \(r_i\) may be \(1\);
the physical prior row is then the output's zero-weight mate.

Write \(\ell\) for the common blind functional, and use the degree-two
normalized blind row polynomials \(P_j\) from equation (1) of that
proof. Thus for every blind physical axis \(e_g\) the actual tap
into the \(j\)-th silent row is
\(\tau\ell(e_g)P_j(c_g/u)\), with \(\tau\ne0\) the blind scalar of
output 13. For \(I_a(f)=\int_0^a f(X)\,dX\) standing for the
coefficientwise primitive,
\[
 I_{r_j}(f)= I_1(P_j f)-\sum_{i=1}^3\lambda_iP_j(r_i)f(r_i)
                     +\sum_{i<j}\nu_{ji}f(r_i),
 \qquad f(0)=0,\quad \deg f\le5.                         \tag{1}
\]
Here \(\lambda_i=A_{13,s_i}/u\) and
\(\nu_{ji}=A_{s_j,s_i}/u\) are original physical taps of the
normalized tableau, not pooled seed values. These identities use
its genuine monomial stage orders six and eight at the respective
rows. They do not assume a sign of any tap or compare the numerical
order of the abscissae.

## 2. Earn the three quadratic rows from two small linear systems

Put \(W=X\prod_{i=1}^3(X-r_i)\). For \(f=W,XW\) all
tap terms in (1) vanish. The two equations constrain each quadratic
\(P_j\) and use the same moment matrix
\[
 G_{ab}=I_1(WX^{a+b}),\qquad 0\le a,b\le1 .
\]
The replay below proves \(G\) invertible in every geometric case.
Let \(P_j^0\) be the unique affine solution for row \(j\), and
let \(V\) be the unique monic quadratic with
\(I_1(VW)=I_1(VXW)=0\).
Thus \(P_j=P_j^0+z_jV\) for an unknown \(z_j\).

For \(i=1,2,3\), choose \(f_i=X\prod_{k\ne i}(X-r_k)\).
For any \(j\le i\), the true earlier-tap term in (1) vanishes:
the one internal provider with \(f_i(r_k)\ne0\) is provider \(i\),
which is not earlier than row \(j\). Define
\[
 R_{ji}=I_1(P_j^0 f_i)-I_{r_j}(f_i),
 \qquad L_i=I_1(V f_i),\qquad V_i=V(r_i).
\]
Then the actual port equation is
\[
 R_{ji}+z_jL_i
      =\lambda_i f_i(r_i)\bigl(P_j^0(r_i)+z_jV_i\bigr).    \tag{2}
\]
Compare row 1 with row 2 at \(i=2,3\), and row 1 with row 3
at \(i=3\). Eliminating the common \(\lambda_i f_i(r_i)\)
does **not** divide by a tap or the value of any \(P_j\).
The two bilinear terms are both \(z_1z_j L_iV_i\) and cancel.
The three resulting linear equations for \(z_1,z_2,z_3\) are
\[
\begin{split}
 (L_iP_j^0(r_i)-R_{ji}V_i)z_1
 +(R_{1i}V_i-L_iP_1^0(r_i))z_j\\
 \quad=-\bigl(R_{1i}P_j^0(r_i)-R_{ji}P_1^0(r_i)\bigr).
\end{split}                                                \tag{3}
\]
Therefore all three true row polynomials are determined by these
fixed-grid equations alone.

## 3. Exact replay and field transfer

The companion replay constructs the rational monic beta Jacobi
polynomial \(J_7\) of weight \(X(1-X)\), verifies its ordinary
orthogonality and its reflection parity, and checks that its reduction
at \(103\) has seven distinct roots, all away from \(0,1\).
By the normalized grid those are precisely the forward internal
clocks before scaling by \(u\). The replay uses the exact splitting
field over \(\mathbb F_{103}\) and checks all
\(7(7\cdot6\cdot5)=1470\) ordered quadruples consisting of \(u\)
and the ordered three provider clocks. It does not demand that \(u\)
be different from all three. In each case:

1. The moment matrix \(G\) and the consistency matrix (3) are
   invertible, and each resulting \(z_j\) is nonzero.
2. Each pair of the three resulting quadratics is coprime.
3. At every port \(i\), at least one of the coefficients of
   \(\lambda_i\) in (2) is nonzero and its reconstructed value is
   nonzero. The replay also checks consistency across all earlier
   rows usable for that port: all port/residual pairs are proportional.
   Thus it does not infer a nonzero tap from a \(0/0\) case.

For the characteristic-zero transfer, take the subring \(R\) of the
Jacobi splitting field generated over \(\mathbb Z_{(103)}\) by the
seven roots. The polynomial is monic with \(103\)-integral coefficients;
the ring is a finite torsion-free, hence finite free, algebra over
\(\mathbb Z_{(103)}\). At every maximal ideal over \(103\) the seven
roots reduce distinctly and avoid \(0,1\). Since the replay uses all
geometric cases, \(u\), the two determinants, and all three leading
coefficients are units in \(R\). The columns computed by the two
linear systems thus belong to \(R[X]\). Their fixed-degree pairwise
resultants reduce to nonzero elements in every such residue field,
so are nonzero in characteristic zero as well. At any of those
places a nonzero port in (2) has unit coefficient and a nonzero
reduction of its recovered tap, hence the actual characteristic-zero
tap cannot vanish. The uniqueness of the two linear systems
identifies these algebraic coefficients with the true ones in the
tableau field. Nothing here requires reduction of the original
tableau or of an unrelated blind clock. A nonzero resultant excludes
common roots even in a field extending the geometric root field.

## 4. Deduce the physical order

A blind coordinate \(g\) with \(\ell(e_g)\ne0\) after the second
silent provider could not be read by either of the first two providers:
the two taps are literally zero by strictness. It would give a
common root \(c_g/u\) of \(P_1\) and \(P_2\), contradiction.
So all \(\ell\)-active blind positions precede that second provider.

In the live branch no blind coordinate is later than the last
\(\ell\)-active blind one. Indeed an axis in such a trailing blind
suffix lies in \(F_5\) by the common-blind kernel description, and
its \(A\)-column lies in \(F_6\) and, by strictness, is supported on
later blind axes only. These zero-weight rows can be deleted together
without changing any remaining stage vector or the ordinary order,
contradicting the width-25 floor. Consequently all eight physical
blind stages precede the second silent provider. The stage-13 census
then places that second and third provider at stages 11 and 12.
If the first provider precedes stage 10, stage 10 is the last blind
row, is \(\ell\)-active, and its clock divided by \(u\) is an actual
root of \(P_1\) by the same strictness argument.

Run the standalone replay with Python and python-flint:

    python3 replay.py
