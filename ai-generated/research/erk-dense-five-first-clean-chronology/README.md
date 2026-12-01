# A four- or five-label dense-five head must first be clean at raw five

Let \(L\) be a strictly explicit real eight-row tableau with an actual
linear pure-polynomial decoder \(D\) through rooted size five. Require
that the actual stage vectors through size five span all eight physical
coordinates, and that the last physical row is \(I_\theta D\) for
\(\theta\ne0\), where \(I_u p=\int_0^u p(X)\,dX\).
If the true quadratic defect occurs at four or five distinct clock
labels, the first nonzero clean receiver is physical row five
(one-based). In particular, four consecutive dirty receivers after the
literal origin are impossible, including both dirty-zero positions.
This is not an ordinary order or width bound without the stated frame
and terminal premises.

## Actual low features and first-clean budget

Put \(c=L\mathbf1,\ C=\operatorname{diag}c\), and
\[
 d=Lc-c^2/2,\quad e=Lc^2-c^3/3,\quad f=Ld,\quad
 g=Lc^3-c^4/4,\quad h=L(Cd).
\]
These are literal zero-model rooted combinations. By the
[defect-label pruning](../erk-dense-five-defect-label-pruning/README.md),
the full kernel is \(K=\langle d,Cd,C^2d\rangle\). The original
two-size-two-child root also gives \(d^2\in K\), so \(d=Q(c)\) on
dirty rows for a nonzero polynomial \(Q\) of degree at most two.
Since \(e,Ce,f,Cf\in K\) and there are at least four dirty labels,
\(e=E(c)d,\ f=F(c)d\) for affine \(E,F\).
The actual \(g,h\) are \(G(c)d,H(c)d\) for quadratic \(G,H\).
The whole actual through-five profiles are therefore identical
on two dirty rows at one clock, or on two clean rows at one clock,
contradicting the full frame. A clean zero duplicates the literal
origin, and no clean nonzero row can occur before raw five:
its actual fourfold chain must be nonzero.

There are at least three clean labels with \(Q\ne0\); otherwise a
nonzero quadratic \(T\) vanishing at those labels would give the
nonzero pure polynomial \(QT(c)=T(C)d\in K\), impossible.
The literal last row is clean, since it reads \(I_\theta\) on the
true low inputs. Thus some clean nonzero receiver precedes it.
Whenever the first such clock is \(u\), the true vector
\(C(Q(c)-d)\) vanishes on all its previous physical slots, including
the origin. Applying \(L\) to that alias gives the actual gate
\[
                                I_u(XQ)=0.                       \tag{1}
\]
No sign assumption is made on the row taps or abscissae.

## Three nonzero dirty labels before the proposed fourth

Normalize the first dirty clock to one by a nonzero scale. Denote
the next two dirty clocks by \(b,s\), distinct from each other and
from \(0,1\). The actual third-row tap into row two is \(j\); the
first two defects are \(D_1=-1/2,\ D_b=j-b^2/2\ne0\).
If \(j=0\), \(F=0,\ E=2X/3\); the actual \(Ld=0\) on raw four
forces \(Lc^2=0\), so its nonzero clock gives \(D_s=-s^2/2\).
Then \(Q=-X^2/2\), contrary to (1).
If \(U=b^2-b-2j=0\), \(F=(X-1)/2\), and the two earlier defects
equal \(-c/2\). The actual \(Ld=F(s)D_s\) forces \(D_s=-s/2\).
Then \(Q=-X/2\), also contrary to (1).

In the remaining case solve the actual \(Lc,Lc^2\) equations for
the two nonorigin taps at raw four with \(D_s\) unknown.
The true \(Ld\) equation is affine in \(D_s\); its coefficient
numerator in the replay is \(T_0\), and its constant has factor
\(sU+3j\). No feasible row can have zero coefficient:
if also \(sU+3j=0\), then \(s\ne3/2\) and substitution of
\(j=sb(1-b)/(3-2s)\) gives
\[
              T_0=-6b^2s(b-1)^2(b-s)(s-1)/(2s-3)^2\ne0.
\]
After the solve \(D_s\ne0\) also gives \(sU+3j\ne0\).

For a proposed new dirty \(y\), use the actual \(L\)-images of two
aliases on the preceding four rows. The first is \(XQ(c)-Cd=0\).
For the second interpolate \(\widetilde Q\) on \(0,1,b,s\), taking
the original \(d\) values (zero at the physical origin). The
second alias is \(\widetilde Q(c)-d=0\). Their required gates are
\[
 \begin{split}
 P(y)&=I_y(XQ)+Q(y)[q_0+q_1E(y)+q_2G(y)-H(y)],\\
 R(y)&=I_y\widetilde Q+
          Q(y)[\widetilde q_1+\widetilde q_2E(y)+\widetilde q_3G(y)-F(y)],
 \end{split}
\]
where \(q_i=[X^i]Q,\ \widetilde q_i=[X^i]\widetilde Q\).
In each divide by the three already used dirty factors. The two
quotients are affine \(p_4y+p_3,\ r_4y+r_3\). Their exact determinant
after the established nonzero factors is \(sB+2jU\), with
\[
                 B=2b^4-4b^3-5b^2j+2b^2+8bj+2j^2-3j.
\]
Hence \(B\ne0,\ s=-2jU/B\). There \(p_3+sp_4=0\).
If \(p_4\ne0\), \(y=s\) duplicates a dirty row. If \(p_4=0\),
the cleared numerator forces \(b^2-2j-1=0\), and the exact
\(Q\) coefficients give \(Q=-1/2\) (the newly displayed
coefficient denominator has \(b^3-2bj-b+4j=4j\ne0\) there).
This violates (1). The substituted gate checks are used
after clearing the original rational denominators. In particular
none of the later simplified auxiliary denominators is a new guard.

## Both dirty-zero positions

If \(b=0\), then \(j\ne0\) and true \(Lc,Lc^2,Ld\) on raw four
give \(D_s=s^2-3s/2\ne0\). Keep \(P\) and replace the second gate
by the actual primitive of the pure alias \(X(X-1)(X-s)\).
The two affine quotients have cleared determinant forcing
\(j=3s/[2(s-2)]\); \(s=2\) does not solve the original determinant.
The resulting second affine numerator is
\(3s(y-s)(4s-5)/(s-2)\), so a new dirty clock forces
\(s=5/4,j=-5/2\). Here \(Q=-X^2+3X-5/2\), and (1) is
\(-u^2((u-2)^2+1)/4=0\), impossible over the reals for \(u\ne0\).

If \(s=0\) but \(b\ne0\), use the pure cubic alias \(X(X-1)(X-b)\).
The exact raw-four affine \(Ld\) consistency for a nonzero defect
there gives \(j(b^2-b-2j)=0\). Both branches are retained.
When \(j=(b^2-b)/2\), a linear combination of the two scaled
affine numerators is \(4by\); when \(j=0\), an appropriate
linear combination is \(-3by\). In either branch \(y=0\)
would repeat the existing dirty zero. All other dirty-zero
placements repeat an already used label.

Thus four dirty receivers immediately following the origin are
impossible. A clean nonzero receiver must occur and none can occur
before raw five, so its index is exactly five.

## Replay

Run `SYMPY_GROUND_TYPES=flint python3 -B verify.py` for exact
characteristic-zero primitive identities from the actual preceding
rows, and `sha256sum -c MANIFEST.sha256` for source integrity.
