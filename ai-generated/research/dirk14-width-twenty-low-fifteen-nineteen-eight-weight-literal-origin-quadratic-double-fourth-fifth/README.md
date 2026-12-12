# Coalescence of proper debuts four and five at nineteen

Work in the normalized real width-twenty DIRK14 seven-pair
chart with \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\),
eight ordinary physical weights and the literal first class
weighted. Use the notation of the
[finite-spectrum proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md).
Suppose a place above 19 has \(\bar\theta^2+14\bar\theta+8=0\);
the proper hull has one double residue root and five simple
residue roots. The exact factorization is recorded in the
[quadratic transport proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-transitive/README.md).

**Theorem.** The two actual lifts of the double residue root
cannot be the fourth and fifth proper debuts \(d,e\).
This excludes all allowable first-three head cases, fourth
diagonal valuations, and fifth completion alternatives in
this placement. There is no Galois group assumption. Other
placements of the double lifts and other rank charts remain
outside the claim.

## 1. The fourth–fifth head difference when the fourth is regular

Write \(H=h_d,\ \eta=h_e,\ \varepsilon=e-d\) and
\(\xi=(\eta-H)/\varepsilon\) in the actual tableau.
The residue of \(\varepsilon\) is zero, while
\(\varepsilon\ne0\) in characteristic zero. The first-three
roles and their differences from each other, zero, and \(d\)
are all units. Thus the simultaneous Hermite formulas
for \(\phi,\psi,p_0\) are integral after scaling the
first-three heads to have integral entries with one unit.
For now suppose this is the all-live case with \(L=\chi(d)\)
a unit, and normalize \(L=1\), set \(F=\phi(d),\ I=\mathcal J\chi(d)\),
and use the actual fourth identities
\[
 H=\mathcal J\phi(d)-IF,\qquad
 Y=p_0(d)+H,\qquad R_4=IY-\mathcal Jp_0(d)=0.
\]
All their coefficients are integral. Let
\(\Xi=\phi-F\chi,\ m=p_0-Y\chi,\ W(x)=1-F(x-d)\).
The zero and primitive-value identities at \(d\) are
\[
       \Xi(d)=0,\quad \mathcal J\Xi(d)=H,\quad
       m(d)=-H,\quad \mathcal Jm(d)=0.
\tag{1}
\]
There is no completion before \(d\); any actual completion
before \(e\) has \(F\sigma=dF+1\) at its clock \(\sigma\).
Since \(Fd-(dF+1)=-1\), it cannot be at \(d\).

As in the
[single-completion proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-rational-reducibility/README.md#2-one-true-completed-pair-masked-or-unmasked),
the scalar and marked fifth row give the eliminated expression
\[
 E(\eta)=(\mathcal J\Xi(e)-\eta W(e))(m(e)+\eta)
                 -\Xi(e)(\mathcal Jm(e)+\eta Y(e-d)).
\]
With no completion this is zero. With a completion the exact
feedback identity is \(\Xi(e)D_0+\Lambda E(\eta)=0\), where
\(D_0\) is the five-row full-mark determinant and \(\Lambda\)
the four-row head-and-\(v\) cofactor. All these equations
have already been derived on the original physical prefix;
there is no projection assumed to be triangular.

After \(\eta=H+\varepsilon\xi\), (1) shows that
\(E(\eta)/\varepsilon^2\) is a quadratic in \(\xi\)
with integral coefficients, and its reduction is
\[
 R_5(\xi)=(HF-\xi)(m'(d)+\xi)-\Xi'(d)H(Y-1).
\tag{2}
\]
Indeed the scalar factors divided by \(\varepsilon\) reduce
to \(HF-\xi,\ m'(d)+\xi\); the marked primitive factor
reduces to \(-H+HY\).
The coefficient of \(\xi^2\) in the exact scaled expression
is \(-W(e)\), a unit. Thus in the no-completion case \(\xi\)
is integral: if it had negative valuation, division by
\(\xi^2\) would leave a nonzero unit equal to zero.
With a completion the feedback equation alone does not
justify this inference. We keep its pole case separate.

## 2. Confluent scalar and marked rows

Let \(S\) be the first three proper labels together with \(d\).
For either scalar bank
\(P=x\prod_{r\in S}(x-r)(x-e)\) and \(xP\),
subtract row \(d\) from row \(e\) and divide the resulting
determinant by the nonzero \(\varepsilon\). The first four
rows have the usual head block \(h_r(1,r,r^2)\) and
\(v(r)=rJ_6(r)\). The scaled last row reduces to
\[
           (\xi,\ d\xi+H,\ d^2\xi+2dH,\ v'(d),\ 0).
\tag{3}
\]
The scalar primitives in the final entry have difference
quotient reducing to \(P(d)\) or \(dP(d)\), both zero.
Write the reduced scalar determinants as \(T_j\xi+B_j\).

For the full mark \(p_h\), first interpolate \(q\) on
\(\{0\}\cup S\) with values zero, \(-h_r\).
Let \(G(x)=x\prod_{r\in S}(x-r)\).
The exact five-proper-node mark is
\[
 p_h(x)=q(x)-
       \frac{\xi+(q(e)-q(d))/\varepsilon}{G(e)/\varepsilon}G(x).
\tag{4}
\]
This shows that its coefficients are integral polynomials
in \(\xi\), without assuming that \(\xi\) is integral.
The denominator \(G(e)/\varepsilon\) is a unit.
In residue (4) is Hermite interpolation with
\(p_h(d)=-H,\ p_h'(d)=-\xi\). For \(p_h,xp_h\) the
determinant rows (3) therefore have final entries
\(-H,-dH\) in place of zero; the ordinary primitive entries
on the four proper rows are computed from (4).
Write the resulting polynomials as \(D_j^*\), each of
degree at most two in \(\xi\). With no completion the
compensated full marks have zero input through the fifth,
so both determinants vanish there.

With a completion put \(\Gamma=dF+1\).
The exact equations \(F D_1-\Gamma D_0=0\) and
\(\Xi(e)D_0+\Lambda E(\eta)=0\), divided by
\(\varepsilon,\varepsilon^2\) respectively, now give
\[
           F D_1^*-\Gamma D_0^*=0,\qquad
           \Xi'(d)D_0^*+\Lambda R_5(\xi)=0.
\tag{5}
\]
For the scalar rank-three bank use four columns
\((Fr-\Gamma)h_r,\ r(Fr-\Gamma)h_r,\ v(r),\mathcal JP(r)\).
A minor containing both \(d,e\) has a reduced difference
row equal to
\((FH-\xi,\ d(FH-\xi)-H,\ v'(d),0)\).
A minor omitting \(e\) retains the first four rows;
omitting \(d\) similarly gives their same reduced determinant.
The two diagonal conditions retain the first four rows
with marked primitives (4), appending the homogeneous
pair rows \((F^2,F\Gamma,\Gamma^2,0,-YF)\) and
\((F^2,F\Gamma,\Gamma^2,0,-Y\Gamma)\). They are affine
in \(\xi\). This applies also to an unmasked completion:
the two actual same-clock rows give the pair difference,
not a new ordinary \(v\)-value.

Thus in the completion case the reduced equations consist
of the two scalar lines, (5), the first-four constant
rank minor, the other scalar rank minors and the two
diagonal rows, alongside \(R_4\).
All reductions described here are reductions of the
coefficients of *actual integral polynomials* in \(\xi\);
the earlier row subtraction and division took place
before specializing either the weights or the root gap.

## 3. Nonunit \(L\): a different fourth pivot

For three live first heads, \(H\) is integral after the
least-valuation head normalization even if the fourth
diagonal has a pole. The shared fourth equations give the
monic-up-to-sign quadratic
\[
    [\mathcal J\phi(d)-H][p_0(d)+H]
                  -\phi(d)\mathcal J p_0(d)=0.
\]
Use the three independent Hermite parameters for the first
heads. Denote the linear coefficient rows of
\(\phi(d),\,\chi(d),\,\mathcal J\chi(d)\)
on this triple by \(f,l,i\). In residue the replay verifies
both cross products \(f\times l,\ l\times i\) nonzero.

If the actual fourth diagonal is integral and \(L\) is
nonunit, then \(\bar L=\bar I=0\). Normalize the residue
head triple to \(l\times i\). At this projective point
\(\phi(d)\) is a unit, and the displayed quadratic has
two distinct linear possibilities for \(\bar H\).
Use the exact ratios
\[
             k=\psi(d)/\phi(d),\qquad
             Y_*=(p_0(d)+H)/\phi(d).
\tag{6}
\]
They are integral and \(\bar k=\bar d\).

If the fourth diagonal has negative valuation, the genuine
equations instead give
\(\overline{\phi(d)}=\bar L=\overline{p_0(d)+H}=0\).
Normalize the residue head triple to \(f\times l\).
Let \(U_4=\mathcal J\phi(d)-H,\ 
V_4=\mathcal J\psi(d)-dH,\ Y_4=\mathcal Jp_0(d)\).
Then \(\bar U_4\ne0\) in every such role. The exact
fourth identities give \(U_4=\delta_d\phi(d)\),
\(V_4=\delta_d\psi(d)\), and
\(Y_4=\delta_d(p_0(d)+H)\); hence the ratios in (6)
are \(V_4/U_4,Y_4/U_4\), both integral. This case
does not divide by a residue zero of \(\phi(d)\).

In either nonunit case use the scalar
\(\Xi=\psi-k\phi\) and the mark \(m=p_0-Y_*\phi\).
The scalar multiplier is \(x-k\), and the marked
primitive correction is \(\eta Y_*\). Thus at \(d\)
\[
 \Xi(d)=0,\quad \mathcal J\Xi(d)=H(d-k),\quad
 m(d)=-H,\quad \mathcal Jm(d)=-HY_*.
\]
The difference of the fifth eliminated equations divided
by \(\varepsilon^2\) now gives
\[
 (-H-(d-k)\xi)(m'(d)+\xi)-\Xi'(d)(-H+Y_*\xi).
\tag{7}
\]
Use (7) in place of (2), and use \((f_*,g_*)=(1,k)\)
for the fourth pair \((F,\Gamma)\) in the rank and
diagonal equations. Indeed the completion clock must
be \(k\), and its diagonal is \(Y_*\) by the same
physical pair subtraction. The marked feedback proof
uses the same actual fifth tap. In the minor with both
\(d,e\), the first entry of the difference row is now
\(f_*H+(f_*d-g_*)\xi\), and the next is \(d\) times
that entry plus \((f_*d-g_*)H\). The last two entries
stay \(v'(d),0\). The two singular or the one pole
point per initial triple passes both the pole and the
finite-\(\xi\) checks, with and without a completion.

## 4. One dead first head: exact cancellation before reduction

Write the initial roles as \(a,t,u\), with \(t\) dead
and the two live heads normalized to \(1,z\), \(z\ne0\).
Use the actual early-dead cut of the
[finite-spectrum proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md#2-the-finite-equation-systems-defining-delta).
In its notation let \(U,V\) be the affine scalar
multiplier numerators at \(d\) (the actual multipliers
are \(U/z,V/z\)), and let \(D,N,X\) be the scalar
fourth minors. The three fourth identities give
\[
           D H=zN,\qquad D\delta_d=X,\qquad
           X(p_0(d)D+zN)-\mathcal Jp_0(d)D^2=0.
\tag{8}
\]
The third is a cubic or lower in \(z\).
The replay checks \(N\) is a unit, so \(D\ne0\)
in characteristic zero by the first identity, and
the cubic has unit leading coefficient. Hence \(z\)
is integral, without asserting its residue nonzero.

Multiply each of the \(d,e\) rows of the two genuine
scalar determinants by \(D\), subtract the \(d\) row
from the \(e\) row and divide by \(\varepsilon\).
With \(\mathbf g(r)=(1,r,r^2)\), the last head row
is exactly
\[
 D\xi\,\mathbf g(e)+zN\,
          \frac{\mathbf g(e)-\mathbf g(d)}{\varepsilon}.
\tag{9}
\]
The fourth head row is \(zN\,\mathbf g(d)\), and the
scalar tail entries on both scaled rows carry a factor
\(D\). The row differences in (9) and in both tail
entries are polynomial divided differences. No
valuation is assigned to \(H\) or \(\xi\) in this step.

Write the exact scaled determinants as
\(T_j(z)\xi+B_j(z)\). A coefficient of \(\xi\) uses
the last row in the head block with factor \(D\), and
two others among the nonzero head rows at \(a,u,d\);
at least one carries \(z\). Thus \(Dz\) divides
\(T_j\) polynomially. In \(B_j\), at least two of
the three head rows carry \(z\), because only the
head at \(a\) lacks it. Thus \(z^2\) divides \(B_j\)
polynomially. Consequently
\((T_0B_1-T_1B_0)/(Dz^3)\) is an exact polynomial
with integral coefficients, vanishing at the actual
\(z\) since \(D,z\ne0\) in characteristic zero.
We do **not** divide either residue by \(D\) or \(z\).
This is the reduced quadratic in the replay, coprime
to (8) in all 60 oriented cases. Only the scalar
fifth equations were used here, so no completion
placement is assumed.

## 5. Finite checks

For three live heads there are ten first-three subsets
of five simple residue roots. Their prefix basis is
invariant under permuting the first three role labels.
The residue arithmetic treats the ten regular planes,
the twenty singular points, and the ten fourth-pole
points. In an integral-\(\xi\) regular plane, eliminate
it against **both** scalar lines by homogeneous
cross-products, without assuming either slope a unit.
Use the fourth polynomial, the scalar-line
cross-product and the indicated no-completion or
completion conditions. At a nonintegral \(\xi\)
divide each exact equation by its prescribed top
power of \(\xi\). The resulting highest coefficients,
together with the unchanged constant rank condition
where applicable, exclude each allowed pole. In the
finite nonunit-\(L\) cases, the univariate equations
in \(\xi\) have unit gcd. All prescribed degrees are
taken before reduction.

The other first-three possibility is one dead head;
the two-live minimum follows from the true parent
prefix. Its sixty checks distinguish the dead label
and orient both surviving live labels. There are no
other placements tested in this packet.

The standard fibre and direct Buchberger modes are
used for the regular planes; univariate checks use
the finite polynomial gcd and an independent explicit
remainder loop. This is an exact written local case
closure, not a Lean-native proof or an unrestricted
stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
