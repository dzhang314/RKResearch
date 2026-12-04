# The first nonzero clean clock in the three-layer core is physical stage five

**Theorem.** Suppose a real strict explicit tableau has the genuine
three-layer forward pure spaces through grade four:
\[
 d=Ac-c^{\odot2}/2,\qquad F_3=d\mathcal P_1(C),\qquad
 F_4=d\mathcal P_2(C),\qquad d^{\odot2}=dD(c),\quad
 D\in\mathcal P_2,\quad D(0)\ne0 .
\]
A stage is clean if \(d_i=0\), and dirty otherwise. Assume there
are at least two distinct nonzero clean clocks. There are exactly
**three distinct dirty clocks** before the first nonzero clean
clock, and each contributes a nonzero net dirty tap to that clean
stage. If the tableau has no removable pair of identical incoming
rows, the first nonzero clean stage is **physical 5**.

This is independent of the number or signs of output weights,
adjoint ranks, and all assumptions on the affine forward marker.
The [original real three-layer two-head core](../erk12-nineteen-full-spread-r2-lower-core/README.md)
has precisely these low spaces and \(D(0)\ne0\); the usual clean-clock
moment bound supplies more than two nonzero labels there. In a width-19
order-12 real tableau, a removable duplicate would give a forbidden
width-18 tableau. The result therefore applies to both the actual
late-surplus \(q=3\) and the protected \(q=5\) subcases.

**Correction.** The [previous first-clean argument, §1](../erk12-nineteen-protected-two-five-three-layer-first-clean/README.md)
correctly shows \(J(XD)(p)=0\) at the first nonzero clean clock
\(p\), and that the earlier dirty clocks are zeros of
\(J(XD)-D B_2\) for a quadratic \(B_2\). Its assertion that
\(p\) also zeros this latter polynomial does not follow:
\(d_i=0\) at the clean row is different from \(D(p)=0\);
in fact \(D(p)\ne0\). We do not use that assertion. The proof
below independently excludes the *whole* four-dirty-predecessor
case, rather than assuming a coincidence between \(p\) and an old
dirty clock. In particular no first-clean-six branch is needed
in the no-shared or [active-shared](../erk12-nineteen-protected-two-five-three-layer-active-shared-silent-complete/README.md)
three-layer singleton dispatch.

## A polynomial remainder for each initial dirty hull

Write \(Jf(X)=\int_0^X f(t)\,dt\), and let \(p\) be the first
nonzero clean clock. The actual vector \(X(D-d)\), evaluated with
\(C\) and the true \(d\), vanishes on all dirty sites and all clean
zeros. Its scalar model is \(XD\) and its primitive discrepancy
lies in \(F_4\), so \(J(XD)(p)=0\). Thus \(D\) is not constant.
At a hypothetical \(D(p)=0\), the degree-at-most-two polynomial
\(J(XD)/X^2\) would have a double root at \(p\), since
\([J(XD)]'=XD\). It is not zero identically and would have no other
nonzero root. At the first different nonzero clean clock the strictly
preceding clean inputs \(xD(x)\) at \(0,p\) are all zero, whereas
\(J(XD)\) cannot vanish at this new clock. This is impossible,
so \(D(p)\ne0\).

At every earlier dirty clock \(\delta\), \(J(XD)(\delta)\) agrees
with \(D(\delta)\) times a single quadratic since the same true
primitive lies in \(F_4\) after its scalar model is subtracted.
The polynomial \(J(XD)-DB_2\) cannot vanish identically:
as \(D(0)\ne0\), divisibility of \(J(XD)\) by a nonconstant \(D\)
would require \(D\) to divide \(J(XD)/X^2\). These polynomials
have the same degree \(m=1\) or 2, but the leading- and
constant-coefficient ratios are \(1/(m+2)\) and \(1/2\).
If \(\deg D=1\), this already permits at most three distinct dirty
predecessor labels.

Suppose now there are at least four distinct dirty predecessor
labels \(\delta_1,\ldots,\delta_4\) in order of first appearance.
The preceding paragraph forces \(\deg D=2\). Divide \(D\) and
the numerical defect by the same nonzero leading coefficient.
Write the normalized amplitude as \(D(X)=X^2+uX+v\), \(v\ne0\),
and the normalized numerical column as \(\widehat d\).
Since \(J(XD)/X^2=X^2/4+uX/3+v/2\) has a simple real root
\(p\), its discriminant is positive:
\[
                             2u^2-9v>0 .                           \tag{1}
\]
Set \(H_k(X)=\prod_{j=1}^k(X-\delta_j)\).
For \(k=2,3\), the actual input with scalar model
\(vH_k-H_k(0)D\) and pure correction \(H_k(0)\widehat d\)
vanishes on every predecessor through the first occurrence of
\(\delta_{k+1}\), *excluding that receiving row*. Indeed it is
\(vH_k\) at all earlier dirty coordinates and zero at clean
zeros. This also holds before each earlier \(\delta_j\) used in the
interpolation, even with repeats. Its actual primitive has zero
readings there. Its true discrepancy is of grade at most \(k+1\),
where the pure space is \(\widehat d\mathcal P_{k-1}(C)\).
Consequently the polynomial \(E(H_k)=J(vH_k-H_k(0)D)\)
minus \(D\) times a polynomial of degree at most \(k-1\) is
a scalar multiple of \(H_{k+1}\): it has all \(k+1\) different
roots and degree at most \(k+1\). The same argument for \(X(D-\widehat d)\)
at the four dirty clocks gives a scalar multiple of \(H_4\).
We have thus proved the following three proportionalities modulo \(D\):
\[
 E(H_2)\equiv\alpha H_3,\qquad E(H_3)\equiv\beta H_4,\qquad
                J(XD)\equiv\gamma H_4\pmod D .                      \tag{2}
\]
The first two constants are not assumed nonzero.

## Three congruences force the next two dirty labels to coincide

For polynomials \(f,g\), let \([f,g]=f_1g_0-g_1f_0\), where
\(f_1X+f_0,\ g_1X+g_0\) are their remainders modulo the monic \(D\).
Write \(H_2=X^2+lX+k\), let \(A_0=J(XD)\), and define
\[
 M=[E(H_2),H_2],\qquad N=[E(H_2),XH_2],\qquad
                          S=(MX-N)H_2 .                            \tag{3}
\]
The first congruence gives \(M\delta_3=N\), also when \(M=0\).
Thus \(S=MH_3\), and the last two give
\([A_0,E(S)]=0\). Direct reduction of these quadratics gives
\[
 [A_0,E(S)] =
 \frac{v^4}{72}(2ku-3lv+uv)\operatorname{Res}(D,H_2).              \tag{4}
\]
The resultant is nonzero since \(D(\delta_1)D(\delta_2)\ne0\).
Hence \(l=u(2k+v)/(3v)\). With this substituted, (3) gives
\[
 N=-uv(v-k)^2/18,\qquad M=-(v-k)^2(u^2-6v)/18.
\]
If \(k=v\), then \(l=u\) and \(H_2=D\), contradicting the same
nonzero dirty amplitudes. If \(u^2=6v\), then \(u\ne0,\ N\ne0\)
but \(M=0\), contradicting \(M\delta_3=N\). Therefore
\(\delta_3=uv/(u^2-6v)\).

Finally put \(M_4=[A_0,S]\) and \(N_4=[A_0,XS]\). Equation (2)
implies \(M_4\delta_4=N_4\). The same reduction gives
\[
 M_4=-v(v-k)^3(u^2-6v)(2u^2-9v)/648,\qquad
 N_4=-uv^2(v-k)^3(2u^2-9v)/648.
\]
By (1) and the previous guards, \(M_4\ne0\). Consequently
\(\delta_4=uv/(u^2-6v)=\delta_3\), the desired contradiction.
This proof need not divide by any of the dirty clocks, so a dirty
clock at zero is included.

## Exact original physical position

At the first nonzero clean stage, both \(A\widehat d\) and
\(A(C\widehat d)\) vanish by the genuine low pure spaces.
The net incoming taps, grouped by dirty clock and multiplied by
its nonzero amplitude, thus have vanishing zeroth and first moments.
If at most two such groups were nonzero, both would vanish. Then
\((Ac)_i=p^2/2\) would be zero, since all other predecessors
are clean at zero. Thus there are at least three distinct dirty
clocks and each of the now exactly three groups contributes.

Before that first clean, suppose a dirty clock or the clean origin
is repeated for the first time. Its incoming row and that of the
earlier matching stage have equal evaluations on
\(\mathbf1,c,c^{\odot2},c^{\odot3},d\): the row sums agree and all
scalar primitive discrepancies through input degree three, and
\(Ad\), are \(d\) times a fixed polynomial of the clock.
In the padded preceding physical prefix there is only the clean
origin and at most three distinct dirty representatives.
On distinct numerical clocks the first four columns perform
ordinary interpolation. If one dirty representative also has
clock zero, \(d\) separates it from the clean origin because
\(D(0)\ne0\); at every other clock the row has only one
representative. The five columns therefore span the whole prefix.
The padded incoming rows are literally identical, a removable
duplicate. Without such a duplicate the prefix has exactly one
clean origin and three distinct dirties: \(p\) is physical 5.

The packet includes a characteristic-zero symbolic check of (4)
and all exceptional factors, not a native Lean proof.
