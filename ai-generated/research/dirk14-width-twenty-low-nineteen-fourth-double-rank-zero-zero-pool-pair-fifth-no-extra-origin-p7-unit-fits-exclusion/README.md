# Fifth pole without an extra origin: no place above seven has both fit coefficients unit

**Exact scope.** Use the original real ordinary DIRK14 width-twenty tuple \((12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic, zero-\(\xi\)-pool active double, two ordinary weighted exterior cleans and literal exterior unweighted first ghost, removing only the other exterior pure axis from the principal array. Assume the first physical pole is the fifth proper retained debut, with no additional actual retained numerical origin before it. Then at every compatible place above seven, either the actual first-three primitive multiplier \(\lambda\) has a pole or \(\lambda\) is a unit and the first-three affine intercept \(\alpha\) has a pole. In particular the unit-\((\lambda,\alpha)\) fifth chart is excluded; the two nonunit branches and the sixth proper debut remain open. This is not an unrestricted stage-count change.

## 1. Numerical transfer without the extra-origin assumptions

Use the actual first proper retained labels \(r,e,t,d\), with monic complementary quartic \(P_4\), actual pole \(\rho\), \(S=r+e\), \(P=re\), \(u=P/S^2,\ h=1/S,\ D=6u-1,\ t=S u/D\). The exact \(\lambda\) is defined by \(Jp_0(c)=\lambda P_4(c)\) at \(r,e,t\), where \(p_0=x(x-r)(x-e)\). The affine intercept is \(\alpha=S u/[5(9u-2)]\) as in the true first-three fit. This is an algebraic parameter field before invoking any unit assumption.

At any extending place above seven, use only **statement 1** of the [p7 good-place theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-fourth-late-origin-p7-good-place/README.md): \(u,h,D,r,e,t\) are units. The reason this statement applies is that the first physical pole follows the third proper debut. It has no extra-origin premise. \(P_4\) is integral, with all four Gauss roots reducing to \(1/2\) by the same source. Suppose \(\lambda,\alpha\) are units at this place. Then \(9u-2\) is a unit since \(S,u\) are units. The two other guard values are ruled out **only from first-three proportionality**, as follows.

* If \(\bar u=4=5/24\), then \(\bar\tau=2\). The actual normalized \(C_2,C_1,C_0\) reduce to \(0,3,1\), respectively. With the undoubled Gauss coefficient residues \((2,5,4,4)\), \(R_2\) reduces to \(5h^2+h+3\). Its only roots are \(-1,-2\); at them \((\bar R_1,\bar R_0)=(3,2),(5,1)\). Neither pair is proportional to \((3,1)\). Thus \(\bar u\ne4\).
* If \(\bar u=1/4\), the normalized cubic with roots \(r/S,e/S,t/S\) reduces to \((z-1/2)^3\). The exact monic division says that this cubic divides \(\lambda P_4(Sz)/S^4-Q(z)\), \(Q(z)=z^4/4-z^3/3+uz^2/2\). After reduction its formal derivative at \(1/2\) vanishes. Since \(Q'(1/2)=0\), \(\lambda\) is a unit, and the monic quartic there is \((z-\bar h/2)^4\), this forces \(\bar h/2=1/2\). But then the value \(Q(1/2)=1/192\ne0\) contradicts the same division. Thus \(4u-1\) is a unit. The double-scaling normalized \(k=h/2\) is a unit too.

These are exactly the ground guards of the pinned [Stage A determinant](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-fourth-late-origin-p7-stage-a/RESULT.md). Its symbolic \(F,G\) take only first-three proportions after the same normalization; no origin equation, fourth clock, or actual diagonal was an operand. All the original first-three proportions hold in the present chart. Therefore the same observed factorization forces \(u^2+2u+3=0\) at this place, and the pure arithmetic \(k\)-gcd/calibration in §§1–2 of the [F49 collision proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-fourth-late-origin-p7-f49-collision-exclusion/README.md) applies to these numerical coefficients. We use no chronology-dependent assertion from that proof. In particular the normalized data upon doubling all clocks are
\[
       s=2+6u,\quad t=6+3u,\quad W_3=X^3-(1+2u)X^2+(4+5u)X+2+2u,
       \quad W_0=2+2u,\quad u^2=4+5u .
\]
The true fourth polynomial \(F_4\) is the same homogeneous scalar identity from the [actual off-pole fourth row](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-finite-fourth-prefix/README.md#2-no-extra-origin-before-the-fourth): there is no earlier extra origin. In doubled residue normalization its coefficient calculation is
\[
    \frac{F_4(X)}{W_0}=X^3+2X^2+(2+6u)X+3+4u .
\tag{1}
\]
This is just multiplication using \(U=(4+5u)X+5+6u,\ V=5u X^2+(4+6u)X+5\), rather than an extra-origin read. We have not yet assumed integrality of the fourth clock and have so far only reduced its polynomial's coefficients.

## 2. The actual no-origin row forces a fourth value that fails (1)

Use the true first-pole explicitness and primitive identity from the pinned [no-extra-origin theorem, equation (9)](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-no-extra-origin-first-pole-explicit/README.md#4-actual-primitive-analogue-and-the-distinct-sixth-case). Its \(W_4=(x-d)W_3\) gives the affine physical equation
\[
        d\,[W_3(0)J P_4(\rho)-P_4(0)J W_3(\rho)]
                            +P_4(0)Jp_1(\rho)=0,\qquad p_1=x W_3 .
\tag{2}
\]
The equation comes from the actual ghost tap in a pole row with zero diagonal, not the earlier extra-origin commutator. Under doubling each term of the original quartic identity scales by \(2^9\), so (2) holds with the correspondingly normalized \(d,\rho,P_4,W_3\).

The two coefficients of (2) can now be reduced without any condition on \(d\): they are made from integral \(r,e,t\) and the fixed quartic, with only primitive denominators through five. In the normalized residue \(\rho=1,\ P_4=(x-1)^4,\ P_4(0)=1\) one has
\[
           J P_4(1)=1/5=3,\qquad J W_3(1)=1+5u,\qquad Jp_1(1)=1+u
\]
by integrating the displayed cubic and \(x\) times it. Thus the bracket reduces to \(5+u\), a unit, and the constant to \(1+u\), also a unit. Equation (2) proves the **actual** fourth clock is a unit and its doubled residue must be
\[
             X=-\frac{1+u}{5+u}=s=2+6u .
\]
Indeed \((5+u)(2+6u)=-1-u\). Now \(s^2=1+u,\ s^3=5+3u\), so the right side of (1) at \(X=s\) is \(4+3u\ne0\), contradicting the true fourth read. This covers every residue field containing the unique first-three quadratic and uses no assumption about whether \(d\) shares an earlier or pole residue.

Finally, \(\lambda\) cannot have positive valuation at any such place, because one of \(Jp_0(r)=r^3(2e-r)/12\) and \(Jp_0(e)=e^3(2r-e)/12\) is a unit (their two vanishing linear factors would contradict the nonzero residue clocks in characteristic seven), while both corresponding quartic values are integral. Also \(\alpha\) has nonpositive valuation since \(S,u\) are units and \(9u-2\) is integral. Thus the only remaining possibilities are precisely the two named nonunit branches. No new arithmetic scan ran and no claim about sixth follows.
