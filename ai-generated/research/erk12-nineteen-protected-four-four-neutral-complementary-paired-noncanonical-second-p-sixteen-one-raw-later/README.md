# Noncanonical final-Q tail: the two late raws must precede the first P-score if the second P-score is stage 16

**Statement.** Retain the original real strictly explicit width-19 order-twelve [protected neutral complementary four/four paired nonliteral hypotheses](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-nonliteral/README.md). The later four-peer \(Q\)-fibre has no canonical peer, the honest \(Q\)-score \(H\) belongs to the final positive pair, and \(hA\ne0\). Write \(C_1<C_2\) for the earlier two positive \(P\)-scores. If \(C_2=16\), then both late raws must come before \(C_1\). In addition the reflected slope cannot be \(1/2\), **in any ordering**. No claim on unrestricted width 19 follows.

The [earlier-exterior exclusion](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-earlier-exterior/README.md) lets us assume \(a=12\), the first honest score, and \(I>a\). The three entries 13–15 are \(C_1,I,R\), with \(R\) the later \(q\)-raw and \(I\) the exterior raw. We exclude four orders by treating the actual three taps between these three stages as unknowns. All seven conditions used on them are affine; their coefficients depend on just two scalar parameters. The exceptional slope, where the usual three-column solve fails, is treated first.

## 1. Two parameters for every admissible original tableau

Keep the stage and clock conventions of the earlier-exterior exclusion: \(s_j=1-c_j,\ u=s_{C_1},v=s_{C_2},d=s_D,t=s_H=s_R,z=s_I\). The honest stages \(S=17,L=18\), in either order \(D,H\), have reflected clocks \(y,x\), respectively. All of \(u,v,d,t,z\) are distinct, but **zero is allowed for \(z\)**. The six stages are \(h\)-active; write \(K_i=A_{i,a}\ne0\) at the four other honest scores. Let \(\beta_i\) be their ordinary weights. Three true first-score moments annihilate \(1,s,s^2\), with masses \(h_{C_1}K_{C_1},h_{C_2}K_{C_2},h_DK_D,M,h_IA_{I,a}\) at \(u,v,d,t,z\), where \(M=h_HK_H+h_RA_{R,a}\ne0\). With \(\mu=h_HK_H/M,\lambda=1-\mu\), both \(\mu,\lambda\) are nonzero. These are the original [two-site values and projected loading](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-seventeen-final-q/README.md#2-a-loading-that-removes-the-slope-from-the-forward-data).

Take the two scalar parameters to be the actual slope \(\tau\) in \(hA=h\tau(Y-x)\), and \(U=M(t-z)/[h_D(d-z)]\). For \(i=C_1,C_2\) let \(H_i=h_i(s_i-z)/[h_D(d-z)]\). Projecting the first-score moments gives
\[
 H_{C_1}=-\frac{U(t-v)+K_D(d-v)}{K_{C_1}(u-v)},\qquad
 H_{C_2}=-\frac{U(t-u)+K_D(d-u)}{K_{C_2}(v-u)}.
\tag{1}
\]
In particular \(H_{C_1},H_{C_2},U\ne0\). From the actual adjacent suffix, \(\chi h_S=-\beta_S y^2,\ h_L=-\beta_Lx^2,\ \chi=1+2\tau(y-x)/x\ne0\). The original \(C_2\)-column only has later contributions at \(S,L\). Formula (2) of the earlier-exterior proof applies without an assumption on \(A_{I,a}\); it uses only these two suffix sites. Write
\[
 A_v=(1-2\tau)v+3\tau y,\quad
 G_v=[1-2\tau+2\tau(\tau+1)y/x]v-\tau y(2\tau-1),\quad
 h_{C_2}=-\beta_{C_2}v^2 A_v/G_v.
\tag{2}
\]
The numerator factors \(A_v,G_v\) cannot vanish simultaneously by the [fixed-clock coprimality calculation](../erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete/README.md#2-earlier-p-at-16-earn-the-first-score-location-and-the-movable-clock) with the same distinct fixed clocks \(v,y,x\). The actual column identity and \(h_{C_2}\ne0\) therefore guard both.

Putting \(r=h_{C_2}/h_D\), equation (1) gives \(z=(rv-H_{C_2}d)/(r-H_{C_2})\); a zero denominator would give \(0=H_{C_2}(v-d)\). Hence all of \(z,h_{C_1},M,\lambda\) are now rational functions of \(U,\tau\). This does **not** identify an unknown raw clock with a Lobatto clock. The calculation keeps it symbolic.

## 2. Handle the singular slope without inverting the suffix matrix

If \(\tau=1/2\), then \(h_j=-x\beta_j s_j\) at \(j=C_2,S,L\), by (2) and the original final-pair formulas. Write \(w=h+xbY\). The genuine adjoint equations give
\[
 wA=\tfrac12 wY .
\tag{3}
\]
The terminal coordinate of \(w\) is zero, as are \(C_2,S,L\). Its coordinate at \(R\) is \(h_R\ne0\). The last nonzero coordinate of \(w\) therefore has reflected clock zero by strict triangularity applied to (3), and is at or after \(R\) among 13–15. Only \(I\) can have this clock: all positive Lobatto interior clocks have nonzero reflections. Hence \(z=0\) and \(I>R\). The only possibilities are \(C_1,R,I\), \(R,C_1,I\), \(R,I,C_1\).

All the ordinary data, three suffix \(h\)-values, and exterior clock are fixed. Project the first-score moments against \(s(s-u)\) and \(s(s-t)\) to obtain
\[
 M=-\frac{h_{C_2}K_{C_2}(v-u)v+h_DK_D(d-u)d}{(t-u)t},\qquad
 h_{C_1}=-\frac{h_{C_2}K_{C_2}(v-t)v+h_DK_D(d-t)d}{K_{C_1}(u-t)u}.
\tag{4}
\]
Instead of the singular three-column solve, keep **all 15** entries in the strict six-by-six normalized tail as unknowns. The actual three adjoints on all six columns give eighteen linear equations. Add the three forward comparisons and the two quadratic comparisons described in §3. At all 15 fixed orientations, both orders of \(H,D\), and all three remaining physical orders, direct characteristic-zero Gaussian elimination gives coefficient rank 14 and augmented rank 15. This excludes \(\tau=1/2\) in the whole placement.

## 3. Seven necessary affine equations in three actual taps

Now \(\tau\ne0,1/2\). Write \(\widehat A_{ij}=h_iA_{ij}/h_j,\ \widehat b_j=b_j/h_j,\ \widehat\gamma_j=(\widehat b_j s_j^2+1)/2\) on the six sites. The ordinary weight is zero on \(R,I\). The three actual rows are \(bYA=\gamma,\ bY^2A=bY^3/3+hE(Y),\ hA=h\tau(Y-x)\), with \(E(s)=s/3+\tau(2y/(3x)-1)(s-x)\). A suffix site \(i\) has coefficient column \((\widehat b_i s_i,\widehat b_i s_i^2,1)^\top\) in these rows. For \(C_2,S,L\) these three columns are independent: the [exact determinant](../erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete/README.md#2-earlier-p-at-16-earn-the-first-score-location-and-the-movable-clock) for the same physical suffix is a nonzero field factor times \(\tau^2(2\tau-1)\) after nonzero column normalization. The replay reconstructs and checks the inverse itself. At \(C_2\) solve the two ordinary rows for the \(S,L\) taps and check the \(hA\) row. At each earlier column subtract its actual contributions among 13–15 before solving the last-three system. Consequently every six-site tap is affine in the three strict entries among 13–15, without assuming that any of these three is nonzero.

For the forward equations use the grade-six selector with \(\lambda,\mu\) at \(R,H\) (normalized values) and negative evaluation cardinals at \(t\) on \(I,C_1,C_2,D\). Use also the genuine [grade-seven selector supported off \(I\)](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-earlier-exterior/README.md#2-one-genuine-forward-condition-using-only-fixed-sites), compensated on \(C_1,C_2,D\). For each, interpolate the **unnormalized** values at the seven honest nodes to get the scalar model. For grade six the pure correction to its primitive is a multiple of \(G=JF\); calibrate at \(a\) (actual advance zero). Impose this equality at \(C_1,C_2\). For grade seven the correction is \(G\) times an affine function; calibrate at \(a,C_1\) using the actual advance at \(C_1\), then impose it at \(C_2\). These give the rows numbered \(0,1,2\) below.

For the other four rows use the genuine memberships
\[
 r_2=\gamma YA-\gamma Y^2/4\in K+hP_2,\qquad
 r_3=\gamma Y^2A-\gamma Y^3/5\in K+hP_3,\qquad
 kA\in K+hP_3.
\tag{5}
\]
Normalize \(k_H/h_H=1\), so \(k_R/h_R=-\mu/\lambda\). Thus on the six-site columns the last reading in (5) is \(\widehat A_{Hj}-(\mu/\lambda)\widehat A_{Rj}\); earlier \(q\)-peers do not occur in these columns. For any of the three rows let \(r(j)\) denote the actual normalized reading at \(j\). Subtract the quadratic interpolating \(r(I),r(D),\lambda r(R)+\mu r(H)\) at \(z,d,t\); the weighted combination cancels the \(K\)-term. For \(r_2\) the differences at \(u,v\) must vanish (rows 3,4). For \(r_3,kA\) the differences divided by \((s-z)(s-d)(s-t)\) must agree at \(u,v\) (rows 5,6). This procedure does not equate the two \(q\)-readings individually.

The seven equations are affine in the three original unknowns. Hence every four-row determinant of the three coefficient columns and the constant column must vanish; no assumption on the rank of the three columns is required. In the scripts the row labels \(0,1,2,3,4,5,6\) are respectively 6C, 6B, 7B, 2C, 2B, 3_, k_; C,B are \(C_1,C_2\).

## 4. Four physical orders

All polynomial operations up to the explicitly indicated reductions use the characteristic-zero degree-eight Lobatto field. Clear only nonzero denominators. In the regular chart these denominators, up to fixed units and factors, are \(U,H_{C_i},\chi,A_v,G_v,\tau,2\tau-1,r-H_{C_2},\lambda,\mu\), the differences of \(z\) from \(u,v,d,t\), and the earned suffix determinant. The dynamic polynomial division routine removes a factor only by exact division in that field; its named factors are populated only from these known nonzero quantities or their products. For a necessary augmented minor or eliminant this loses no actual root.

* **\(C_1=13\)** (orders \(C_1IR,C_1RI\)). Its genuine grade-six advance vanishes, giving a cubic in \(U\) alone. To see this without dividing by the suffix determinant, put \(\ell=(t-z)/[h_D(d-z)]\): the honest model values of that selector divided by \(\ell\) are \(K_H/U\) at \(H\) and the negative fixed cardinal values on \(u,v,d\) divided by \(H_{C_1},H_{C_2},1\) at the three \(P\)-scores. The grade-six scalar equation at \(C_1\) depends only on these four values and the fixed primitive. The replay recomputes this cubic independently of \(\tau\). Use minor 1234 and a second minor: 1346 if \(H=S\) and \(I<R\), or \(H=L\) and \(R<I\); otherwise 2346. The two characteristic-zero bivariate polynomials have a \(\tau\)-resultant coprime to the cubic in \(U\).
* **\(R,C_1,I\)**. Minor 0126 itself reduces to a nonzero cubic in \(U\) with no \(\tau\). Minors 0123 and 0124 are each of bidegree \((2,4)\) in \((\tau,U)\), and their \(\tau\)-resultant is coprime to that cubic.
* **\(I,C_1,R\)**. Take the three minors 0124, 0125, 0234 in that order. Form the two **exact characteristic-zero Sylvester determinants in \(\tau\)** comparing the first to each of the other two, then remove only factors of already guarded univariate \(U\)-polynomials. The two remaining polynomials in \(U\) are coprime.

For the cubic comparisons, the exact bivariate polynomials are reduced at \(w=44\bmod479\), a place of the fixed number field. The computation checks that the degree in \(\tau\) of both bivariate polynomials and the degree in \(U\) of the cubic survive. The specialized \(\tau\)-resultant is therefore the image of the characteristic-zero Sylvester determinant. Its unit gcd with the cubic proves the original resultant is invertible in the finite algebra modulo that cubic: the determinant of multiplication there specializes to a nonzero element, since the cubic's leading coefficient is a unit at the indicated place. For the last pair of univariate eliminants the reductions preserve both degrees and have unit gcd. These computations prove characteristic-zero nonvanishing, not a conclusion about real roots based merely on their absence in a finite field.

**Replay.** Python 3 with python-flint 0.9.0. Each of the 15 fixed-field orientations covers eight physical fixed-clock assignments. The four transcripts contain 90 + 60 + 30 + 30 orientation/order checks. Exact symbolic runs may take several minutes.

    sha256sum -c SHA256SUMS
    set -o pipefail
    for section in singular c-first rci icr; do
      python -B replay.py "$section" | diff -u "$section.expected.txt" -
    done

This is a written proof and exact arithmetic replay. The two orders with both late raws before \(C_1\) are not excluded here.
