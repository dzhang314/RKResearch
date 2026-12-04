# The rank-two cleared-mask branch needs two early reflected repeats or a late terminal partner

**Physical necessity.** In the actual real ordinary width-twenty order-14 rank \((e_6,e_7,e_{11})=(13,14,20)\), take the non-\(C(2)\) three cleared mask case with \(f_4=4\), nonzero ordinary moving coupling, and actual invariant signed rank \(k=2\). This includes all its live and multiple denominator roots, by the [uniform rank theorem](../dirk14-width-twenty-unmarked-three-masks-live-pole-uniform-ranks/README.md).

* If the exterior terminal clock is a singleton, the first two distinct actual reflected weighted proper clocks each have a strictly earlier original physical partner with the same original clock and the same actual head. These two pairs consume the entire invariant core; all masks and all other (clock, head) classes are singletons.
* If the exterior terminal clock is repeated, it is exactly a pair. Its other row must occur strictly after the second distinct actual reflected weighted proper clock in reversed chronology, **or** the two terminal-clock ordinary weights cancel exactly. Cancellation here is only a signed numerical pool, not physical deletion.

We use original \(D_1=D_2=0\), the true \(D_3\in U_r\), the genuine moving \(M_4\) line of \(bw\), and the fact there are no irregular pole fibres at \(k=2\). Thus the signed core is the direct sum of the local sum-zero covectors on classes of equal clock and equal head outside, and the mask classes inside. No assumption of positive weights or exact stage ordering by numerical clock is made.

## 1. A first and second proper weighted event in the original reflected data

Use reversed physical order, \(Y=I-C\), and \(N\) the reversed transpose lower triangular operator. Let \(i_0\) be the first row with \(y_i b_i\ne0\), at nonzero reflected clock \(y_0\). Let \(i_1\) be the first subsequent row with \(y_i b_i\ne0\) and \(y_i\ne y_0\), of clock \(y_1\). These both exist: original exact moments give a positive definite scalar form \(\int_0^1 y\,q(y)^2\,dy\), for \(q\in\mathcal P_1\), which a single nonzero weighted proper numerical label cannot represent. The literal order is independent of the signs or numerical sizes of \(y_0,y_1\).

Before \(i_1\), the only contributing proper input clock of \(Yb\) is \(y_0\). At every such row \(h\), the true \(D_2=0\) and the definition of the actual \(D_3\) give
\[
 (D_3)_h=b_h y_h^2(y_0/2-y_h/3).
\]
Thus it is \(b_h y_0^3/6\) on \(y_0\), and zero elsewhere before \(i_1\). In particular \(D_3\) has a nonzero entry at \(i_0\), and its local annihilation on that actual equal-head class requires a strictly later reflected partner there.

At \(i_1\), write \(b_1\ne0\) and let \(t\) be the aggregate actual weighted tap to all earlier \(y_0\) rows. If \((D_3)_{i_1}=0\), the actual equations at this row are
\[
            t y_0+N_{i_1,i_1} b_1 y_1=b_1y_1^2/2,\qquad
            t y_0^2+N_{i_1,i_1} b_1 y_1^2=b_1y_1^3/3 .
\]
Subtracting \(y_1\) times the first gives \(t y_0(y_0-y_1)=-b_1y_1^3/6\), hence \(t\ne0\). Using the genuinely known earlier entries of \(D_3\) then gives
\[
                            (ND_3)_{i_1}=t y_0^3/6\ne0 .
\]
Also at all earlier reversed rows at \(y_1\) both \(D_3\) and \(ND_3\) vanish: their ordinary weight is zero, the exact \(D_2\) forces their earlier weighted \(y_0\) tap to vanish, and the earlier \(D_3\) values are \(y_0^3/6\) times the ordinary weights on that one clock.

## 2. Terminal singleton: two distinct local repeat charges

At the actual terminal row \(N\) has zero row, while the ordinary \(b_s w_s\) is nonzero. If its exterior clock group is a singleton, every vector of \(U_r\) vanishes there. The actual \(ND_3\in M_4\) has terminal entry zero, so its moving quotient on the genuine line of \(bw\) is zero. Thus \(ND_3\in U_r\).

Now at \(i_1\) either \(D_3\) or \(ND_3\) is nonzero by §1. Since both are local and all their earlier reversed entries at this clock vanish, the zero sum on its individual equal-head class requires another original row of the same head and clock strictly later in reverse. This is a second necessary local dimension, distinct from the class at \(i_0\). Their two dimensions consume the entire core: each class has exactly two raw rows, and every other class, including each of the three masks, is a singleton. At a varying pole there can still be another distinct head value at the same numerical clock, but that other class is a singleton.

## 3. Terminal repeat: the alternative placement or exact cancellation

If the terminal exterior clock repeats, it already spends a local invariant dimension, unrelated to the charge at \(i_0\). Hence both groups are two-row equal-head classes and use the full core. The actual \(D_3\) vanishes at the terminal physical coordinate (which has reflected clock zero), so its zero sum on that pair forces it to vanish at both terminal-clock rows.

Suppose the other terminal-clock row occurs before \(i_1\) in reflected order. At that row the genuine \(D_2=0\) forces the earlier weighted tap at \(y_0\) to vanish because its own \(y\) is zero. Hence \(ND_3\) also vanishes there by the earlier formula; at the true terminal it already vanishes. Sum the moving relation \(ND_3\equiv\lambda bw\pmod{U_r}\) over those two exterior rows. The core sum is zero, so if their ordinary weight pool is nonzero (their common head \(w(1)\ne0\)), one must have \(\lambda=0\), making \(ND_3\in U_r\). The second proper charge from §2 then follows just as before, contradicting the exhausted two dimensions. Thus either that other terminal-clock row lies strictly after \(i_1\) in the reversed order, or the ordinary pool there is zero. In the latter case the two original weights are opposite and nonzero since the actual final weight is nonzero. Equivalently the genuine moving numerator \(T\) of \(bw\) vanishes at original clock 1, because the effective barycentric head there is nonzero and the terminal clock is not a pole.

No actual stage is removed by this argument, and no unproved equality beyond the genuine head profiles through \(E_7\) is used.

## Replay

Both exact modes check the two weighted proper moment equations, the nonzero actual composite term, and the local dimension accounting. They pin the actual moving-line and full order inputs separately. No new unrestricted stage lower bound is claimed.
