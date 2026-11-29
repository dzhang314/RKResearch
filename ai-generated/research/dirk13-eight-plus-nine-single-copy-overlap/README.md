# One coincident old copy does not give a real 17-stage DIRK of order 13 in the eight-plus-nine Hermite family

**A new architectural exclusion, not a lower bound for general DIRK.** The real interval stays 17–18. The nine new clocks remain pairwise distinct with nonzero weights, but now **exactly one** of them has the same abscissa as one of the three old integrated copies. They are separate physical rows with independent weights. The coincidence can be anywhere, including at the true final clock 1. No sign or sorting assumptions are made. The proof at a nonterminal incidence is algebraic over every characteristic-zero field.

Use the old copy/support, degree-five decoder, and physical map `EJ D + N Z` from [the pure distinct-site theorem](../dirk13-eight-plus-nine-ordered-obstruction/README.md), where `Z(u)=u_new−E D u_old`, B=X(X−a)(X−b), and all three old copy clocks are distinct. Keep the **actual size-seven B P3 band**, or the physical nonzero Hermite release with its separate alpha-zero B P3 band and nonzero-alpha input from [the released theorem](../dirk13-eight-plus-nine-nonzero-hermite-bridge/README.md). It is enough for the first steps that B P3 is contained in the space of actual rooted residuals. Evaluation loses rank at the coincident coordinate; we never divide by its B value. Cubic identities on the two physical copies are not assumed. We prove them when needed.

## The first and second physical adjoints are forced

As in the source proof, scalar quadrature through degree 12 gives the exact identity `D_j·Z(u)=L_j(Au)−L_(j+1)(u)/(j+1)` with y=1−x, W_j=w y^j, D_j=NᵀW_j−W_(j+1)/(j+1). It kills every true rooted input at size m if m+j+1≤13. The band and actual monic stars give D_j perpendicular to B P_(8−j) for j=0,…,5.

If the coincidence is **proper**, D0 first has support only there by interpolation on the other eight sites. Hence N_tt=0 at the terminal. All remaining D_j vanish there, and D1,D2 can have support only at the coincidence by interpolating on seven regular proper sites. At any other first proper reverse row, the first three adjoints would require integrating 1,y,y² exactly from 0 to h≠0 using just 0,h; impossible. Thus the coincidence must be the **last proper forward row**. Call it `*`.

If either D0 or D1 had a nonzero entry there, apply its rooted identity to Au. At the overlapping clock, the old physical copy has row J_* D, whence `Z(Au)_* = N_* Z(u)` exactly. Inputs through size 10 are permitted even for D1 (10+1+1+1=13). The true size-seven band and monic stars up to scalar degree nine therefore force the physical row N_* to annihilate B P6. Chronology excludes the terminal, and B vanishes at `*`; the seven earlier regular coefficients of this row must all be zero. The next regular reverse row can then see only ordinate 0 and itself, not `*`, yet its first three polynomial reads are exact. This is the same impossible two-site rule. Thus D0=D1=0 as physical vectors. In particular the reverse overlap row has the two trapezoidal taps and D2 is nonzero at `*`.

If instead the coincidence is at the **terminal**, D0 can only be supported there; D1 kills B P7 on all eight proper clocks and vanishes at the terminal automatically (the terminal column of N has only its diagonal, and y_t=0). If D0_t≠0 then the exact copy identity at the terminal applied to Au forces N_t to annihilate B P7 (u through size 11). It therefore has no off-diagonal taps. At the first proper reverse site D0=0 and D1=0 would force its sole diagonal to equal both y and y/2. Hence D0=0; then N_tt=0. The earlier distinct-site pure-band or nonzero-bridge proof applies: all subsequent divisions by B take place on the eight **proper** sites, where B is nonzero. All old and terminal terms in the final integral are accounted for as before. The characteristic-zero Gram version is given in [the native gate packet](../dirk13-reverse-eliminant-jacobi-native/README.md).

## Nonterminal incidence: localizing the next read

Normalize reverse time by h=1−x_*≠0; Y=(1−x)/h takes values 0,1 at the terminal and `*`. Write Ahat=diag(1/w) Nᵀ diag(w)/h, and let delta be one at `*` and zero elsewhere. Thus Ahat 1=Y, Ahat Y=Y²/2, Ahat Y²=Y³/3+delta/6. Define `z=Ahat delta−delta/2`; it vanishes at 0,1. At a regular site z is the physical reverse tap to `*`. The same exact-copy identity and D2 applied to Au show `w z` annihilates all true Z(u) through size 9, and B P5 in particular. The subtracted multiple of D2 kills these Z as well. Hence on the seven regular proper sites `w_i z_i B_i D7'(x_i)` is constant. This constant is nonzero: the first regular reverse clock q requires the 0,1,q rule to integrate through degree two, giving z_q=q³/[6(q−1)] (subtract q times the first moment from the second). All seven z_i are therefore nonzero.

**If the grade-six bridge v is nonzero**, there is a shorter endgame, independent of the fourth-site lemma below. The source alpha-zero band and the nonzero-alpha input imply D2 kills c^k v for k≤3 as before. In particular v_*=0. For the true nonzero-alpha size-seven input times c^k, k≤2, the size is at most 9, so `wz` kills its residual. That residual is alpha x^k v plus an evaluation in B P_(3+k); this is killed separately by `wz`. Thus `wz v` annihilates P2. Barycentric comparison on the seven regular sites yields v_i=B_i R3(x_i), deg R3≤3. The same equality is automatic at `*`, since v_*=B_*=0. The scalar test wv perpendicular to P6, with (1−X)S for every S∈P5, gives the full quadrature of `X(1−X)(B/X)R3 S`, of degree at most 12. Every old weighted term vanishes at its true copy, the terminal vanishes regardless of v_t, and `*` contributes zero. The rational Jacobi Gram on P5 is nonsingular, so R3=0; the scalar constant test and w_t≠0 then give v_t=0. Contradiction. The real positive-square specialization of this same argument suffices over the reals.

**For the pure band**, on regular sites the barycentric annihilators of B P5, B P4, B P3 are respectively w z times P0, P1, P2. Thus the defects for Ahat Y³,Y⁴,Y⁵ have this form there. On the overlap their values are set by the trapezoidal row. Two nested reads are also necessary. From `wz` annihilating true Z through size 9, use Z((1−c)^m A u) for m=0,1. Its difference from y^m N Z(u) is the evaluation of a degree-≤6+m polynomial vanishing at the three old copies, hence in B P_(3+m), killed. The remaining u has size ≤8−m. The true band and stars give annihilation of B P_(4−m), so `Ahat(Y^m z)=z Q_(m+1)` at all sites. It holds also at 0 and `*` where the input and its image vanish by chronology.

## Eight-site reduced reverse lemma

Delete the isolated `*` and **move** its tap z_i to the terminal column at 0, keeping all causal taps. Call the reduced operator E on 0 plus seven regular clocks. Then z(0)=0, every proper z is nonzero, and

    E 1=Y; E Y=Y²/2−z; E Y²=Y³/3−z;
    E Y^k=Y^(k+1)/(k+1)+z P_(k-3)(Y), k=3,4,5;
    E z=z Q1(Y); E(Yz)=z Q2(Y).

Here the subscripts bound polynomial degrees, and subtraction of the removed time-1 tap only changes a constant in the P's. This flag itself is impossible with four regular sites. The following proof uses no interpolation on the two nonpolynomial features simultaneously.

Let q,t be the first two regular ordinates. The first z_q is as above; the zero sampled cubic Y(Y−q)(Y−t) and its integral against the second row give

    z_t=t³(t−2q)/[6(q−1)(q−2t)].

At q=2t its unsimplified numerator is nonzero, impossible. Also 2q≠t since z_t≠0. At a prefix consisting of previous sites (including 0), take their nodal hull S, the degree-<deg(S) interpolant p of z, and beta=(z(X)−p(X))/S(X) at the next distinct site. Define a linear map T by T1=0, T Y=T Y²=−1, T Y^k=P_(k−3). The relevant T and Q values are already determined by the earlier rows, interpolating only on nonzero z. Let J integrate from zero. Put K=T S, E0=(J S+pK)/S. The diagonal at X equals E0(X)+beta K(X). In addition to the polynomial reads on S, the read on Y S (also determined here) yields

    beta l=c,    l=T(YS)−YK,    c=−[J(YS)−Y J S+p l]/S.

For the nonpolynomial reads, write Y^m p=k_m S+p_m with degree p_m<deg S; L_m=Q_(m+1)−T p_m, M_m=(J p_m−p L_m)/S. All divisions by S are exact from the physically paid reads at the earlier sites. The m=0 read yields `K beta²+(E0−L0)beta+M0=0`; subtraction of Y times this relation from m=1 yields `beta U=C`, with `U=K k1−L1+Y L0`, `C=Y M0−E0 k1−M1`. Consequently the eliminants below never divide by l or U when deriving necessary zero conditions.

Write P=q²−4qt+t², G=q²−3qt+t², H=5q²−14qt+5t². At regular site three the scalar/quadratic eliminant is

    K c²+(E0−L0)c l+M0 l² = (q−1)Y²[P Y+qt(q+t)]²/[200(q−2t)(2q−t)²].

P cannot vanish (that would require t=−q and P=6q²), so x3=−qt(q+t)/P ≠0. The linear slope pivot l(x3) is nonzero unless G=0. In the exceptional case the quadratic discriminant is zero and `2K=(q−1)(q−2t)` is nonzero. In both cases the unique admissible slope is

    beta3=(q+t)(q²−qt+t²)/[6(q−1)(q−2t)P].

Its corresponding z(x3) is `−(2q−t) H(q+t)²t³q³/[6(q−1)P⁴]`, whence H≠0. At regular site four the two linear requirements give V=cU−lC=0. Direct exact recursion gives the identity

    60(q−2t)(2q−t)H V(Y) = Y²(Y−x3)² P².

The prospective fourth ordinate is distinct from zero and x3; contradiction. The square is used solely as a product in a field, not by ordering. `overlap-gate.py` proves all displayed identities over Q(q,t) with Python-FLINT; the exceptional linear pivot is handled by the separately checked quadratic discriminant. Every implicit numerical division specializes only at nonzero node gaps, nonzero earlier z, or the explicit justified factors above. Run `python3 -B overlap-gate.py` with `python-flint` installed.

This excludes one coincidence; it does **not** cover two coincidences, zero new weights, noncopy old output weights, a different decoder or a different grade-seven band.
