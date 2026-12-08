# Cauchy hull reconstruction and the hidden grade-six pairing for every independent-marker pool chart

**Scope.** Retain the full ordinary-image independent fifth-head endpoint-marker width-nineteen real ERK12 chart of the [endpoint pool census](../erk12-nineteen-aligned-five-seven-two-escape-full-image-endpoint-head-census/README.md) and the [independent inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md). Thus the pure marker is \(m=D_5(c)+e_1-e_{19}\) and \(F_5=\mathbb Rd+vP_2+\mathbb Rm,\ F_6=\mathbb Rd+vP_3+mP_1\). All conclusions below assume the nonuniform square \(v^2=vR+mQ\), \(Q\ne0,\ \deg R\le3,\ \deg Q\le1\).

The following new exact results hold.

* In the zero pooled third-adjoint branch, the entire remaining middle clock hull is **uniquely recovered** from the early distinct active hull by five fixed scalar residues, with no middle pairing nonsingularity hypothesis. Only the assignment of the recovered roots to the silent site and to physical active pairs remains finite.
* In the nonzero pooled third-adjoint branch, both the single-clock and the double-clock hulls are recovered from low-degree Cauchy numerators and the true square by a discriminant identity and a fixed-ring modular inverse. In particular there are no double occupied fixed interior roots, and no occupied fixed silent singleton. This handles genuinely mixed pools, not only zero pooled rows.
* In both nonuniform pool branches the ordinary weighted pairing on the two-dimensional pure quotient \(F_6/F_5\) is nondegenerate. The pure hidden prefix/suffix columns are explicit. In the zero-pool branch the two grade-five zero-inlet spaces restrict to the middle with full rank four, even if their pairing is singular. The middle pairing is nonsingular exactly when their two hidden lines have nonzero ordinary pairing; in the both-repeat case it is automatically nonsingular.
* For the both-repeat zero-pool chronology there is an additional compact divided-difference equation from the silent middle diagonal of the actual strict matrix.

These are exact structural reductions and necessary equations, not an exclusion of all variable inlet parameters. The unrestricted real ERK12 bound remains **19--20**. No native Lean.

## 1. Zero pooled third adjoint: a simpler unique clock-hull recovery

Use \(D=D_5\). The zero-pool census gives exactly seven distinct nonfixed active labels, each with two nonzero distinct \(v\)-peers, and one nonfixed silent nondirty nonendpoint label \(\eta\), with \(Q\) a nonzero multiple of \(X-\eta\). The eight distinct labels are the roots of the monic hull \(H_8\). Their ordinary quadrature difference from the fixed seven-node Lobatto rule has Cauchy transform
\[
\frac{\nu}{D(X)H_8(X)},\qquad \nu\ne0.
\]
The fixed interior roots \(\xi\) of \(D\) all have nonzero weights
\[
\omega_\xi=\frac1{42\,\xi^2(1-\xi)^2 D'(\xi)^2}.
\]
Hence all five fixed residues give \(\omega_\xi D'(\xi)H_8(\xi)=-\nu\).

Let \(H_E\) be the monic hull of all distinct active labels already appearing in the two first-seven inlets. In each direction the inlet has five active physical positions and either one completed pair and three singleton labels (fresh) or two completed pairs and one singleton label (repeat). Completed pairs cannot recur elsewhere. Let \(s\in\{6,4,2\}\) be the total number of early singleton occurrences, and \(l\) the number of cross-end singleton matches. As in the [middle clock recovery](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-clock-recovery/README.md), the number of completely new active labels in the five middle positions is \(n=2-s/2+l\in\{0,1,2\}\). Thus \(\deg H_E=7-n\).

The unfinished monic hull \(H_{\rm new}=H_8/H_E\) includes precisely these \(n\) new active labels and the silent \(\eta\), and has degree \(n+1\le3\). Its values at the five fixed roots must satisfy
\[
H_{\rm new}(\xi)=-\nu\,\frac{1}{\omega_\xi D'(\xi)H_E(\xi)}.
\]
There is a unique interpolant \(Z\in P_4\) of the five reciprocals on the right without \(-\nu\), because the fixed roots are simple and not occupied. The actual \(Z\) must have degree exactly \(n+1\). Once this degree condition holds, monicity forces
\[
H_{\rm new}=Z/\operatorname{lc}(Z),\qquad -\nu=1/\operatorname{lc}(Z).
\]
Equivalently \(Z\) is the degree-less-than-five remainder
\[
 Z\equiv 42X^2(1-X)^2D'(X)H_E(X)^{-1}\pmod D ,
\]
where the inverse exists by the no-fixed-label condition. This is both a rigorous degree check and an exact unique hull reconstruction. The recovered polynomial must have \(n+1\) distinct real roots, disjoint from all early and fixed labels. There are only \(n+1\) choices for which of them is the silent root; the other roots are the new active pairs.

In particular no hypothesis about \(G_0\) or \(G_A\) is needed. This strengthens the earlier pencil-subset recovery. If \(G_0\) is nonsingular, the new active roots must moreover satisfy its quartic clock-pencil gate, but this is an additional test, not part of the reconstruction.

## 2. Nonzero pooled third adjoint: the exact discriminant and fixed congruence

Write \(N\) for the fifteen nondirty nonliteral-endpoint physical positions. The two other nonliteral positions form the equal-clock quadratic pair and have opposite weights. On \(N\), the marker is \(D(c_i)\), and each clock has at most two physical peers, with different \(v\)-values if there are two.

Let \(L\) be the number of distinct labels on \(N\), and let \(H=H_d H_s\) be their monic hull, with \(H_d\) the distinct double-label hull and \(H_s\) the distinct singleton hull. Their degrees are respectively \(d=15-L\) and \(s=2L-15\). The two actual paired hosts have nonzero \(D\)-values by the independent-inlet theorem, so \(d\ge2\). In this branch the row \(Bv\) has a nonzero scalar pool; its moments vanish through degree eight, so \(L\ge10\). Consequently
\[
10\le L\le13,\qquad 2\le d\le5.
\]

For a label \(x\) on \(N\), let \(b_x,\gamma_x,\mu_x\) be its ordinary, \(bv\), and \(bv^2\) pools. The true square gives \(\mu_x=R(x)\gamma_x+D(x)Q(x)b_x\). The two literal endpoint weights already equal the fixed weights \(1/42\), and the quadratic pair contributes zero to both the usual difference and the marked/head pools. Thus the exact ordinary Cauchy difference and the weighted cubic-head transform are
\[
\mathcal B(X)=\frac{U(X)}{D(X)H(X)},\qquad
\mathcal G(X)=\frac{V(X)}{H(X)},\qquad V\ne0.
\]
This notation allows fixed roots to be occupied: in that event the displayed product denominator has a repeated factor that is actually cancelled. Moment vanishing through degrees eleven and eight, respectively, gives the bounds \(\deg U\le L-8,\ \deg V\le L-10\).

Multiplication of the ordinary Cauchy difference by \(D\) gives exactly the marker-weight row transform \(U/H\). Indeed it removes the fixed interior atoms, and the polynomial quotient terms vanish by the paid lower ordinary moments. Similarly the cubic square transforms exactly as
\[
\mathcal M_2(X)=\sum_x\frac{\mu_x}{X-x}=\frac{P_2(X)}{H(X)},
\qquad P_2=RV+QU,\qquad \deg P_2\le L-7 .
\]
The polynomial quotient terms here vanish by the paid \(Bv\) and \(Bm\) moments.

Consider
\[
\mathcal S(X)=D(X)V(X)^2-U(X)P_2(X).
\]
Its degree is at most \(2L-15=s\). At a singleton \(x\) not a fixed root, the numerator values are
\(U(x)=D(x)H'(x)b_x,\ V(x)=H'(x)\gamma_x,\ P_2(x)=H'(x)\mu_x\).
Since \(\gamma_x^2=b_x\mu_x\) for one physical peer, \(\mathcal S(x)=0\). At a fixed occupied root \(x\), \(U(x)=0\) by cancellation of the apparent double pole in \(\mathcal B\), so also \(\mathcal S(x)=0\).

At a nonfixed double host, the same identity instead gives
\[
\mathcal S(x)=-D(x)H'(x)^2 b_i b_j (v_i-v_j)^2\ne0.
\]
Every factor is nonzero by the established local two-peer feature rank and the nonzero individual weights. In particular \(\mathcal S\) is not identically zero. It vanishes at all \(s\) distinct singleton labels, so has degree exactly \(s\), with
\[
\boxed{\mathcal S=\kappa H_s,\quad \kappa\ne0.}              \tag{1}
\]
Consequently no double label can be a fixed root (such a root would be an additional zero of \(\mathcal S\)). No fixed occupied singleton can be silent either: then \(U(x)=V(x)=D(x)=0\), giving a double zero of \(\mathcal S\), whereas \(H_s\) has only simple roots.

At every nonfixed singleton, \(U(x)\ne0\), because its ordinary weight is nonzero. At every fixed occupied singleton \(V(x)\ne0\) by the exclusion of silence. Thus \(U,V\) are coprime: a common complex root would by (1) be a singleton root, and neither kind permits a common zero. A nonfixed silent singleton, if present, has \(V(x)=0\), \(U(x)\ne0\), so (1) forces \(Q(x)=0\). There is therefore at most one silent singleton, only at the affine root. A double can have one silent peer only at that same affine root (fixed doubles are excluded).

There is a second exact **fixed-root congruence**, valid equally at missing and occupied fixed nodes:
\[
\boxed{H_d P_2\equiv 42\kappa X^2(1-X)^2D'(X)\pmod D.}    \tag{2}
\]
At a fixed interior root \(\xi\) that is missing from \(H\), the actual ordinary residue is \(-\omega_\xi\), hence \(U(\xi)=-\omega_\xi D'(\xi)H(\xi)\ne0\). Evaluating (1) there yields
\[
H_d(\xi)P_2(\xi)=
-\kappa H(\xi)/U(\xi)=\kappa/(\omega_\xi D'(\xi)).
\]
At an occupied fixed singleton \(\xi\), its sole nonzero \(v\)-read is \(R(\xi)\ne0\), by the true square at \(D(\xi)=0\). Write its ordinary weight as \(b\ne0\). Here
\[
U'(\xi)=(b-\omega_\xi)D'(\xi)H'(\xi),\quad
V(\xi)=b R(\xi)H'(\xi),\quad U(\xi)=0 .
\]
Differentiate (1):
\[
\kappa H_s'(\xi)=D'(\xi)V(\xi)^2-R(\xi)V(\xi)U'(\xi)
               =D'(\xi)H'(\xi)^2 b\omega_\xi R(\xi)^2 .
\]
Since \(H'=H_d H_s'\) at that singleton, and \(P_2(\xi)=b R(\xi)^2H'(\xi)\), this gives the very same formula for \(H_dP_2(\xi)\). Inserting the fixed weight formula proves (2) at all five simple roots.

In particular \(P_2\) is coprime to \(D\). The right side of (2) is nonzero at its simple interior roots, and \(H_d\) has no fixed root. Thus the **double hull is uniquely recovered** from \(U,V,R,Q\) and the leading \(\kappa\) of (1). Let \(T_d\) be the unique remainder of degree less than five of
\(42\kappa X^2(1-X)^2D'P_2^{-1}\) modulo \(D\).
If \(d\le4\), then \(H_d=T_d\) and one checks that this remainder is monic of degree exactly \(d\). If \(d=5\), then \(H_d=T_d+D/132\), the unique monic degree-five polynomial with that remainder. In both cases \(H_s=\mathcal S/\kappa\) is already determined.

This recovers **all** mixed-pool labels, as roots of these two fixed-by-parameter polynomials. They must have the stipulated simple, disjoint real roots. At a nonfixed singleton the actual value is \(v=D V/U\) and its weight is \(U/(D H')\). At a fixed singleton it is \(v=R(\xi)\ne0\) with weight \(V(\xi)/(R(\xi)H'(\xi))\); the derivative check above enforces the ordinary residue cancellation. At a double label the two values are the distinct real roots of \(Y^2-R(x)Y-D(x)Q(x)=0\), and their two individual weights are uniquely recovered from the pools \(b_x,\gamma_x\), by solving two linear equations. Their nonzero product is enforced by the nonzero determinant in (1). Permuting those roots among the two physical positions is still a finite choice. This is a uniform low-degree algebraic recovery, not a claim that choosing arbitrary such polynomials yields an actual tableau.

## 3. The pure quotient pairing is always nondegenerate in the nonuniform chart

Set \(\langle u,v\rangle=u^{\mathsf T}Bv\). Since grade \(5+6\le11\), the genuine pure \(F_5\) annihilates \(F_6\) under this pairing. The quotient \(F_6/F_5\) has dimension two, with representatives \(v c^3,\ m c\), by the full sixth clock spread and the one-clock \(d\)-support.

In the nonzero-pool chart use the preceding numerators. Denote by \(u_*\), \(v_*\), \(p_*\) their coefficient reads in degrees \(L-8,\ L-10,\ L-7\) respectively (zero if the actual degree is lower). The first possibly nonzero Laurent moments of the three transforms \(U/H,V/H,P_2/H\) are precisely these three coefficients. The exact pairing Gram matrix on the two representatives is therefore
\[
G_{\rm pure}=\begin{pmatrix}p_*&132v_*\\132v_*&132u_*\end{pmatrix}.
\]
For the first entry use the \(bv^2\) moment of degree six. For the cross entry, use \(m=D(c)\) on \(N\) and the \(Bv\) moments through degree eight: the leading \(132c^9\) term of \(D(c)c^4\) is the only possible contribution. For the last entry, use the marker moments through degree six: its \(132c^7\) term in \(D(c)c^2\) gives the result. The quadratic pair's two equal-clock marker reads cancel with opposite weights, and literal endpoints have zero marker and \(v\). By the leading coefficient of (1), \(\kappa=132v_*^2-u_*p_*\), so
\[
\det(G_{\rm pure})=-132\kappa\ne0.                           \tag{3}
\]

In the zero-pool case the transforms are \(U/H_8=\nu/H_8,\ V=0,\ P_2=Q\nu\) and the sole singleton hull is \(X-\eta\). Write \(Q=q_1(X-\eta)\) with \(q_1\ne0\). The same direct moments give
\[
G_{\rm pure}=\nu\begin{pmatrix}q_1&0\\0&132\end{pmatrix},    \tag{4}
\]
again nonsingular. Thus the radical of the actual restriction to \(F_6\) is precisely \(F_5\) in every nonuniform independent-marker pool branch.

## 4. Explicit pure hidden lines in each middle pairing

In the fresh forward inlet, let \(T_2\) be the unique quadratic interpolating \(D(c_i)/v_i\) at its three distinct harmonic nonzero \(v\)-reads (physical 3,6,7). The actual pure grade-six column
\[
z_f=(C-pI)(m-vT_2(c))-\frac{(\theta-p)D(\theta)}{d_2}d
\]
vanishes on all first seven stages, including both paired reads at \(p\); it also vanishes on the other quadratic peer and on both literal endpoints. Its class in \(F_6/F_5\) has coordinates \((-\tau_f,1)\), where \(\tau_f=[X^2]T_2\). In the repeat inlet, take simply \(z_f=v H_f(c)\), where \(H_f\) is the monic degree-three early nondirty hull. It has the same zeros and class \((1,0)\). The same constructions in the reflected direction, using physical clocks and original normalizations of \(m,v,d\), give a genuine grade-six suffix-zero pure \(z_r\) with analogous coordinates. The reflected pure representatives are legitimate because the original/reflected low flags coincide and \(m^\dagger=-m,\ v^\dagger,d^\dagger\) are nonzero scalar multiples.

In every independent-marker chart, \(z_f\) has a nonzero middle restriction. Otherwise it would be supported on at most the five nondirty nonendpoint physical positions of the suffix, since it is also zero at the suffix quadratic peer and literal terminal. Its paid pure scalar moments through degree five force each of its weighted clock pools zero by Vandermonde. Every singleton remaining support read is consequently zero. At most two double labels can remain, and the additionally paid products with \(v c^j,\ 0\le j\le2\), force each pooled \(bv z_f\) there zero as well. On two unequal \(v\)-peers these two local equations and the nonzero weights force both \(z_f\)-reads zero. This contradicts its nonzero quotient class. Identical reasoning proves \(z_r|_M\ne0\).

By the genuine original/reflected mixed payment, the suffix grade-five zero-inlet columns annihilate \(z_f|_M\), and the prefix columns annihilate \(z_r|_M\). Strict prefix/suffix zeros ensure the mixed pairing has no outside-middle contribution. Thus these are explicit nonzero hidden directions even before proving any middle pairing determinant.

## 5. In the zero-pool branch both zero-inlet spaces restrict injectively to the middle

Retain the zero-pool census and the early singleton overlap count \(s_f,s_r,l,n\) of §1. Each \(s_i\) is 3 for fresh or 1 for repeat; the corresponding number of completed early pairs is \(k_i=(5-s_i)/2\).

Suppose an actual grade-five forward prefix-zero column were also zero on all five middle stages. On nondirty nonendpoints it has the form \(\Pi(c)+v R_2(c)\) with \(\deg\Pi\le5,\ \deg R_2\le2\), where \(\Pi=\pi+\gamma D\) comes from its scalar model and marker coefficient. On every **complete pair** contained in the prefix and middle, subtracting two unequal \(v\)-reads forces \(R_2\) zero at that label. There are
\[
k_f+(s_f-l)+n
\]
such distinct pairs: completed forward pairs, unmatched forward singletons whose second peers are in the middle, and new middle pairs. Since \(n=2-(s_f+s_r)/2+l\), this is \(k_f+2+(s_f-s_r)/2\), always at least three in the four possible freshness choices. Hence \(R_2=0\).

The number of distinct nondirty labels in the prefix together with the middle is precisely
\[
k_f+s_f+n+1+s_r-l=(11+s_r)/2,
\]
at least six. Here \(1\) accounts for the single silent middle site and \(s_r-l\) for unmatched reflected partners. Thus \(\Pi=0\). At the literal origin the actual scalar model has \(\pi(0)=0\), so \(\Pi(0)=\gamma D(0)=-\gamma=0\). Hence \(\gamma=\pi=0\). The quadratic peer then kills the remaining \(d\)-coefficient. This proves the column is zero and establishes rank four of the middle restriction, independent of its pairing determinant. The reflected proof is identical, using \(\pi(1)=0\).

Write \((\alpha_f,\beta_f)\), \((\alpha_r,\beta_r)\) for the pure quotient coordinates of the two hidden lines from §4. Since both input/output restrictions now have rank four, the middle \(G_0\) is singular **if and only if**
\[
\langle z_r,z_f\rangle=0.
\]
Indeed the two annihilator lines are exactly the spans of the middle restrictions of \(z_r,z_f\) respectively. A nonzero input kernel of \(G_0\) is therefore precisely the event that the latter line lies in the input column space, equivalently its pairing with the former vanishes. Outside-middle products of these two hidden columns are zero. Thus (4) gives the explicit determinant-degeneracy criterion
\[
q_1\alpha_f\alpha_r+132\beta_f\beta_r=0.                    \tag{5}
\]
In particular if both inlets repeat, both classes are \((1,0)\), and \(q_1\ne0\) proves \(G_0\) automatically nonsingular. With exactly one fresh end singularity can occur only if its interpolating \(T_2\) has zero quadratic leader. With both fresh ends (5) is the equally explicit condition on their leaders and the true affine slope. No nonsingularity of the once-advanced pairing is asserted.

No requirement that the middle restriction of a degree-six pure column be independently chosen is hidden in this argument: the two lines were built from the actual pure flag and their supports were proved directly.

## 6. Both-repeat zero pool: a strict diagonal gives a three-point divided difference

Let \(p,a\) be the two completed forward pair labels (the own first pair and the genuine sixth/seventh repeat), and \(q,b\) the two completed reflected pair labels. All four are distinct, since a completed pair has exactly its two physical peers. Let
\[
P_f=(X-p)(X-a),\quad P_r=(X-q)(X-b),\quad
H_7=P_fP_r L_3
\]
where \(L_3\) is the monic hull of the other three active labels (including the two first-half clocks, counted distinctly, and any new labels). This covers either possible singleton-overlap count. Write \(F=P_f L_3,\ G=P_r L_3\), monic degree-five polynomials. \(F\) vanishes at every forward early nondirty nonendpoint label and at every active middle label; \(G\) does so in the reflected direction. Neither vanishes at the unique silent middle clock \(\eta\).

Exactly as with the middle hull columns, the actual grade-five prefix-zero column \(u=F(c)+F(0)e-dF(\theta)/d_2\) has model \(f=F+F(0)D\); the suffix-zero \(w=G(c)-G(1)e-dG(\theta)/d_2\) has physical scalar model \(g=G-G(1)D\). On middle coordinates they are supported only at the one silent site, with respective nonzero values \(F(\eta),G(\eta)\). The actual strict middle diagonal is zero. Its paid once-advanced pairing therefore requires
\[
0=\int_0^1 g(X)\,J f(X)\,dX.                               \tag{6}
\]
Here all models have their true grades and the mixed advanced payment is through grade eleven.

This is equivalently a very compact residue equation. The fixed rule gives \(\int D\,Jf=Jf(1)/42\), since \(D\) kills its fixed interior roots and \(Jf(0)=0\). Ordinary exact quadrature of \(G Jf\) cancels that same terminal term when subtracting \(G(1)\int D Jf\); literal origin contributes zero and the equal-clock quadratic pair cancels. Thus the right side of (6) equals the sum
\[
\sum_{x\in\{p,a,\eta\}} b_x G(x)\,Jf(x).
\]
Those are exactly the remaining labels where \(G\) is nonzero. The ordinary difference gives \(b_x=\nu/[D(x)H_8'(x)]\) there, and \(H_8=(X-\eta)P_f G\). Put \(K_f=(X-\eta)P_f\). All three roots of \(K_f\) are distinct and \(G\) is nonzero there. Canceling gives the exact divided-difference requirement
\[
\boxed{\displaystyle
\sum_{x\in\{p,a,\eta\}}\frac{Jf(x)}{D(x)K_f'(x)}=0.}        \tag{7}
\]
In other words, the three actual values of the function \(Jf/D\) at \(p,a,\eta\) must lie on a single affine function. No unknown tableau tap occurs in this equation. The reflected expression is equivalent by integration by parts. All divisors are guarded by the original nonfixed and distinct-label census, and \(\nu\ne0\).

If moreover \(G_A\) is nonsingular, one gets immediate extra placement restrictions. In the both-repeat case the scalar-only middle subspace of each zero-inlet space has dimension three, formed by its degree-three early hull times the three degree-at-most-two scalar polynomials with the endpoint corrections of the earlier theorem. Each subspace is supported on precisely three **distinct** remaining middle labels and spans all clock-constant vectors on them by interpolation. Deleting any middle position that is the sole peer of one of those three labels drops its rank by one, so the whole input (or output) space would then have rank at most three. But rank-four \(G_A\) of a strictly triangular five-site block requires the first four input rows and last four output rows have rank four. In particular the silent site cannot be the first or the last middle position. If the two early singleton clocks do not overlap, the unmatched reflected singleton's partner cannot be last (its clock is a unique nonzero-support input label), and the unmatched forward partner cannot be first, by reflection. New pair positions are not excluded by this rank argument.

These are exact additional diagonal and chronology tests for the already uniquely reconstructed clock hull, not an exclusion by themselves. The continuous inlet parameters and singular once-advanced cases still require work.
