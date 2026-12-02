# Real DIRK14 width 19: no early forward origin collision in the unsaturated four-head placement

This is an independent **unsaturated-only** restriction. Use the [literal eight-head residual](../dirk14-m5-unsaturated-nonzero-pool-eight-heads/README.md) and the [actual four-head zero-diagonal refund](../dirk14-m5-unsaturated-invisible-grade-eight/README.md): real width-19 order-14 literal terminal-one C(2) invisible \(M_5\), \(f_5=3,\ k=1,\ z_{\rm core}=2\), nonzero numerically pooled reverse head. There are four distinct off-pole heads between fifth and sixth clean in reverse-last order, and both exceptional \(\tau\) classes are after the sixth. Then **none of the three remaining off-pole heads in the earlier forward prefix can have clock zero.** This does not assume matching \(L\), does not apply to \(f_5=4\), and does not close the remaining nonmatching case.

Indeed let \(\alpha>0\) be the first proper interior clean forward clock. Its actual earliest physical row has zero diagonal by the true four-head mixed refund. The earlier forward physical representatives can have nonzero taps only to the three earlier off-pole head classes, the two complementary classes at \(\tau\), the literal clean origin class, and the one \(h\)-mask. Here “earlier” for classes means their earliest forward physical representative is earlier; a later physical repeat contributes no new clock. The \(h\)-mask has total tap zero at this actual clean row because \(A h\in F_4\) and the actual \(h\) is a nonzero constant multiple of its literal indicator. The scalar primitive at this clean is exact for every polynomial of degree at most six by the true \(F_7\) strip, which vanishes there.

If one of the three earlier off-pole head labels is zero, there are only three distinct nonzero labels for the remaining scalar tap sum: the other two head labels and \(\tau\). All three are physically present, may have arbitrary tap signs, and \(\tau\ne0\) by \(G(\tau)\ne0\). Let \(R_3\) be their monic hull. For every \(T\in\mathcal P_2\), the polynomial \(xR_3(x)T(x)\) vanishes on the actual incoming tap labels except the \(h\)-mask, whose total tap is zero. The zero actual diagonal also kills its current value. It follows that
\[
                   \int_0^\alpha xR_3(x)T(x)\,dx=0 .
\]
On scaling to \([0,1]\), the positive \(x\,dx\) Gram on quadratic differences gives the unique monic cubic
\[
                       P(X)=X^3-\frac{12}{7}X^2+\frac67 X-\frac4{35}.
\]
Its three orthogonality moments are checked by exact rational arithmetic; the argument needs no sign assertion for the individual taps.

The same three labels are the first three distinct nonzero scalar-base clocks in the **actual chronological \(h\)-line quotient**, before the clean \(\alpha\). All rows of the erased literal mask are silent in the base and the projected \(v=Ah\), since \(v\) is constant on that class. Every other earlier nonzero scalar-base row belongs to precisely the stated three labels, including both distinct amplitudes of the \(\tau\) label. Earlier repeated clocks and active zero are handled by the anchored-input chronology used for the [true unsaturated third-debut law](../dirk14-m5-unsaturated-zero-pool-exclusion/README.md), §3: its rank input is \(F_5=\mathbb Rh\oplus v\mathcal P_1\) and its primitives/commutators through grade five, independent of how the \(h\)-mask was obtained. Thus in their actual debut order the scaled labels \(a,b,c\) must satisfy
\[
                    c(a^2+b^2-4ab)+ab(a+b)=0.
\]
The law is homogeneous and can be scaled by the real positive \(\alpha\); the fixed cubic is symmetric in its roots and the test is symmetric only in \(a,b\), so \(c\) is whichever root actually debuts third. Using \(a+b=12/7-c\) and \(ab=6/7-c(a+b)\), the left side reduces modulo \(P(c)=0\) to \(192/245-6c/7\). Its only zero is \(c=32/35\), but \(P(32/35)=4/6125\ne0\), contradiction.

    python3 -B replay.py
    lean -j1 OriginCollision.lean
    sha256sum -c SHA256SUMS

The scalar replay uses only exact rational arithmetic. The module checks the cleared terminal contradiction and the rooted chronological grade payment is the mathematical argument above. No new general stage bound is asserted.
