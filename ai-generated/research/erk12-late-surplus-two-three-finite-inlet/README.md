# Finiteness of the first four nonzero clean clocks in the remaining two/three chart

**Theorem.** In the real, nineteen-stage, late-surplus full-spread
one-adjoint-escape ERK12 chart \((r,q)=(2,3)\), only finitely many
quadruples
\[
             (t,z,\rho,x)=(c_3,c_6/c_3,c_8/c_3,c_{10}/c_3)
\]
can occur. Every coordinate of each such quadruple is a real
algebraic number. In particular there are only finitely many
possibilities for the original clocks in stages 3–10:
\((t,2t,2t,zt,zt,\rho t,\rho t,xt)\).
No singleton, no-sharing, nonconstant-marker, leading-coefficient
or early-determinant hypothesis is appended to the theorem.
It is a finiteness result, **not** a list of solutions: it neither
establishes that any candidate extends to an actual tableau nor
rules them all out. It does not assert finiteness of \(c_2\),
the later clocks, or all the entries of \(A\). The unrestricted
real stage interval remains unchanged.

The point of the proof is to rule out a *whole curve* of initial
clocks. Forward order conditions leave one large irreducible curve.
We show its generic point cannot satisfy the independently
measured backward weights. A finite list of local arithmetic
checks proves this for the curve, rather than merely excluding
one numerical stage pattern.

## 1. Only one curve can still carry a continuously varying inlet

The [three-layer](../erk12-late-surplus-two-three-three-layer-complete/README.md),
[two-layer dirty-first](../erk12-late-surplus-two-layer-u-first-complete/README.md)
and [clean-first zero-eighth](../erk12-late-surplus-two-layer-q-first-zero-eight-complete/README.md)
cases are excluded. In the remaining branch the normalized early
clean clocks are \(2,z,\rho,x\) at physical \(5,7,9,10\); the
four \(v\)-clocks \(1,2,z,\rho\) are nonzero and distinct.
[Both true scalar fits are regular](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md).
Keep its normalized \(S_5,D,K,E_\rho,E,B_\rho,B_*,M,C_*,\tau\);
the **clock** \(\rho\) is called \(r\) in the replay and in the
linked early projection. Write \(P=3z^2-15z+20\) and
\(\mathcal Q(Y)=12P B_*(Y)/(Y^2(Y-2)(Y-z))\).

The physical clean10 inputs and the independently measured
undivided markers at \(\rho,x\) give exactly the three integer
equations \(A_2(z,\rho,x)=f_\rho(z,\rho,t)=Z_q(z,\rho,t,x)=0\)
of the [early projection, §§1–2](../erk12-nineteen-protected-two-five-q-first-affine-zero-early-determinant/README.md).
Only the *pre-determinant* projection common to both charts is
used. In particular a calibrated affine marker is not divided by
at a possible shared root. More explicitly, \(A_2\) is the
primitive numerator of
\[
 \frac{-[C_*-(Y-\rho)\tau]\mathcal Q(Y)
                   -6P D(Y)(Y-2)(Y-z)}{Y-\rho}
\]
at \(Y=x\). Use the physical marker \(W_n=W_d W\) where
\(W_n(Y)=-2Y D_5(tY)\), \(W_d(Y)=3\Lambda(Y)\), with
\(\Lambda\) calibrated at \(2,z\) as in the regularity proof.
The scalar fifth input satisfies \(D(Y)W_Y=-JE(Y)\) at
\(Y=\rho,x\). Remove the unit clock factors at \(\rho\) and
monically deflate the cleared \(x\)-polynomial by
\(Y(Y-2)(Y-z)(Y-\rho)\) to obtain \(f_\rho,Z_q\); the remainder
vanishes at the original \(f_\rho=0\).
Padded resultants preserve the necessary implication under
specialized degree loss. With \(R_3=\operatorname{Res}_x(A_2,Z_q)\)
in primitive normalization, the replay checks
\[
 \operatorname{Res}_t(f_\rho,R_3)
   ={\rm const}\, z^{25}(z-2)^{10}\rho^5 G_2(z,\rho)^5
                                                 M_{135}(z,\rho).
\]
The two primitive factors \(G_2,M_{135}\) are irreducible over the
rationals, of bidegrees \((8,2),(135,85)\), respectively. The
other three factors are excluded clock values.

On \(G_2=0\), the [formal-root division, §2](../erk12-nineteen-protected-two-five-q-first-affine-formal-D-root/README.md)
gives \(d_1^2A_2=(d_1Y+d_0)A_1+R\), up to nonzero constant
normalizations, where \(G_2\mid R\), \(A_1\) is linear in \(Y\),
and \(d_1Y+d_0=5P D(Y)\). Hence the actual \(D(x)\ne0\) forces
\(A_1(x)=0\) without dividing by its own leader. The nested
padded resultants of \(A_1,Z_q\), then with \(f_\rho\), then
with \(G_2\) in \(\rho\), give a **nonzero univariate polynomial
of degree 1015** vanishing at \(z\). This conclusion uses neither
\(\Delta\ne0\) nor a later clean-rank statement. It also covers
a specialized zero leading coefficient of \(A_1\). Thus this
component already has only finitely many possible \(z\)'s.

## 2. A one-place check of the generic point of \(M_{135}\)

Suppose, on the second component, that an actual \(z\) is
transcendental over \(\mathbb Q\). Then \(\mathbb Q(z,\rho)\)
is *the function field* of \(M_{135}=0\), by irreducibility.
Consider the point
\[
         p=1009,\qquad (z,\rho)=(6,187)\bmod p .
\]
At this point \(M_{135}=0,\ \partial_\rho M_{135}\ne0,\ G_2\ne0\).

To justify specializing a hypothetical **transcendental** inlet,
choose a \(p\)-adic integer transcendental over \(\mathbb Q\)
congruent to 6 (the residue class is uncountable). For this
choice Hensel's lemma lifts 187 to a root of \(M_{135}\) in
\(\mathbb Z_p\). This sends \(\mathbb Q(z,\rho)\) injectively
to \(\mathbb Q_p\). Extend the embedding to any algebraic
quantities reconstructed below, with values in
\(\overline{\mathbb Q_p}\). At each step a polynomial retaining
its degree and having a unit leader makes its root integral.
We do **not** specialize other free tableau entries, inequalities,
or real order comparisons to a finite field.

The two \(t\) equations \(f_\rho,R_3\) retain degrees five and
ten and have a *linear gcd* in the residue field. Correspondingly
\(A_2,Z_q\) have degrees two and three and a linear \(x\)-gcd.
They give \(t=1004,x=230\) there. In particular \(E(x)\ne0\);
the marker has a nonzero slope and its normalization has a root
\(e=113\), with \(F(te)\ne0\) for \(F(X)=XD_5(X)\).
Consequently the original marker is coprime to \(F\) in the
hypothetical transcendental case. This excludes shared-root and
constant-marker possibilities *only at a transcendental inlet*;
they have not been removed from the finite conclusion.

The [clean-residue result](../erk12-late-surplus-two-layer-clean-poles-and-repeats/README.md)
now makes the head constant on every physical matched status and
clock. Since \(E(x)\ne0\), true grade-five inputs span the first
ten coordinates: separate \(d\), interpolate the six other
numerical labels, and use \(v,Cv,C^2v\) to distinguish the
three split pairs at \(2,z,\rho\). Thus 11 is a fifth new clean,
as a matched row would admit an eighteen-stage contraction.

Use the [genuine fifth-grade input and fifth independent
seventh-grade measurement](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md#2-use-the-fifth-independent-seventh-grade-direction).
The formulas there are not restricted to singular \(D\);
their stated reconstruction needs only \(M_\rho E(x)\ne0\).
Specifically the input \(u\) is zero through 10, has clean values
\(P_*-\tau(M-5E)-\delta E\), and its true clean advance is
\(\Psi M-F_*\). Clear the latter with the marker and remove the
five known roots \(0,2,z,\rho,x\). The remaining quadratic has
unit leader and distinct roots \(258,555\) at the chosen place.
Both numerator readings \(W_d u\) are nonzero (\(834,687\)).
The matrix \(W,CW,C^2W,(JF)(c),G\) of original seventh-grade
probes on the first four nonzero cleans and either new one has
determinants \(163,118\) there, respectively; \(G\) is the
literal dirty8 detector. The five additional dirty indicators
therefore detect all of the true rank-ten \(F_7\).
The commutator \(A^2u+A(Cu)-CAu\) has zero scalar model and
vanishes through 11, hence vanishes globally. The nonzero reading
at 11 gives full grade-five spanning through 11. Thus 12 is a
sixth new clean; its tap into 11 is zero by the commutator, forcing
its clock to be the *other* root. This argument uses both orderings.

## 3. Backward measurements exclude the generic point

By coprimality the nonterminal cleans have eleven different labels.
In physical units seven are now known, and reduce to
\[
                 0,\ 999,\ 979,\ 74,\ 868,\ 728,\ 252.
\]
Apply the [two-layer backward comparison](../erk12-late-surplus-two-layer-u-first-complete/README.md)
to the original tableau, including the case when \(b\), not the
compensated score, supplies the required clean at the double.
The Cauchy congruence \(LH_c+T_*Q_*^2=0\bmod F\) gives a monic
quartic pencil for the other four labels. Its top \(3\times3\)
minor is nonzero. In ascending order its reductions are
\[
 D_0=(976,415,806,0,1),\quad D_1=(895,401,263,1),\quad
             T_0=(0,969,1005),\quad T_1=(0,1006,605).
\]
The required half and double \(u_*,v_*=2u_*-1\) are two
different roots of the eleven-label hull. Two known labels cannot
form this ordered pair. If one is known the parameter is forced
by a checked unit; if neither is known the monic-scalable
degree-six elimination forces \(u_*\) algebraic and integral, then
the parameter again follows by a checked unit. Thus all eleven
clean labels are algebraic over the embedded field before reducing
their scores. **No** free parameter of a putative method is
chosen to have a particular residue.

In every one of the fourteen known/unknown plus six unknown/unknown
configurations the nine eligible values
\[
          (1-j)^2(v_*-j)T_*(j)Q_*(j)/F(j)
\]
are nonzero and pairwise distinct. This is checked in the full
splitting extensions of each reduced quartic. The original half
and first two newly measured reverse scores instead require
two equal values, off the at most two localized exceptional
coordinates. Apart from zero the only fixed-root exception is
the known \(u_*=1/2,v_*=0\) case. Here all dirty labels are
nonzero; the two independent differences of the clean zero
representatives localize both reverse exceptional directions at
zero, and the other two measurements must still agree, as in the
linked comparison. This is the contradiction. It eliminates
every transcendental \(z\) on \(M_{135}\), not one real fibre
\(z=6\).

## 4. Why algebraicity here gives actual finiteness

The set of real admissible \(z\)'s is semialgebraic. For this
fixed number of stages and fixed order the rooted conditions are
finitely many polynomial equations. The chart adds only finite
rank, support, equality, and nonvanishing conditions on the
original real data and their witnesses. Project these conditions
onto \(z\) by the real projection theorem (Tarski–Seidenberg).
A semialgebraic subset of the real line is a finite union of
intervals and points. Our two components admit no transcendental
\(z\), so no interval is possible. The set is finite.

For each fixed \(z\), the two irreducible factors in \(\rho\) have
primitive coefficients in \(\mathbb Q[z]\), so cannot specialize
to a polynomial identically zero; each gives finitely many
algebraic \(\rho\)'s. The corrected \(f_\rho\) cannot vanish
identically in \(t\): before removal of its unit factors it is a
linear combination of \(D_5(\rho t),D_5(2t),D_5(zt)\), with
nonzero first coefficient \(\rho D(\rho) z^2P(z-2)\).
Their coefficients of \(1,t,t^2\) are independent by Vandermonde
at the three distinct clocks. Thus \(t\) has only finitely many
algebraic values. Finally \(A_2\) cannot vanish identically in
\(x\): evaluating its undivided cubic at \(2,z\) would give
\(C_*=(2-\rho)\tau=(z-\rho)\tau\), impossible since
\(\mathcal Q(2)=-4(z-2)\ne0,\ \mathcal Q(z)=z(z-2)P\ne0\)
and \(\tau\ne0\). This proves the claimed finite quadruple census
in principle without mistaking it for an enumerated set.

The certificate is a written characteristic-zero proof plus an
exact arithmetic replay. It is not a native Lean result.
