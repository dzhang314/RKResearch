# Real DIRK14 M6 (1,2): uncompromised cap on true outside heads in the signed nongrid gap

**Exact scope.** In the original real order-14
19-stage DIRK [ungauged signed nongrid ingress](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-clean-five-signed-nongrid-raw-ingress/README.md),
retain actual full \(E_{11}\), original M6
\((1,2)\), \(F_4=U_f\), zero numerical \(bw\)
pools, \(h=e=2\) with original mismatch and
distinct-\(\theta\) guards and the genuine
clean-five no-late tail \(i_3=15\) imposed
independently. The original signed head class
at nongrid \(\theta\) has opposite nonzero
ordinary weights. Do not assume the original
lower raw guard. Then at most **two** actual
outside signed heads occur between the initial
four proper reflected rows and the fifth.
If both signed \(\theta\) rows precede the
fifth in reverse, at most **one** actual
outside head does. All positions are physical,
not sorted by the numerical clock. No general
stage bound changes.

## 1. Two independently compensated scalar primitives

Use original reflected \(y=1-c\), actual
reverse \(N=A^{\mathsf T}\), \(v\) ordinary,
\(d^\sharp=N(vy^2)-vy^3/3\).
The four initial ordinary proper labels
are \(a,b,c,r\), their ratios
\(D_t=d^\sharp_t/v_t\ne0\) by the actual
unshared or mismatched clean read, and
the distinct fifth \(s=1-c_{i_2}\).
Write \(z=1-\theta\),
\(P_4(x)=\prod_{t=a,b,c,r}(x-t)\),
\(q_5(x)=x P_4(x)\), and
\(q_6(x)=(x-s)q_5(x)\).
The local actual \(v|_\theta=\kappa\ell\),
\(\kappa\ne0\), and its genuine advance
\(N\ell=\alpha\ell+d^\sharp R_4(y)\)
has the actual quartic \(R_4\)
vanishing on the four initial labels.
Neither sign of either actual ordinary
weight is removed.

The two scalar discrepancies
\[
        N(vq_m)-v Iq_m=d^\sharp J_m(y)+\beta_m\ell,
          \qquad m=5,6 ,
\]
have \(\deg J_5\le3,\deg J_6\le4\),
by the actual \(M_6,M_7^0\) payline.
Here \(J_m\) denotes the discrepancy
for the test \(q_m\), so \(J_5\) is the
cubic called \(J_6\) in the earlier
single-gap notation. Define
\(\Psi_m=J_m-\kappa q_m(z)R_4\).
Both \(\Psi_m\) have degree at most
four, and their measured values on
the initial four propers are
\[
                   D_t\Psi_m(t)=-I q_m(t).
\]
Indeed both source polynomials kill
every earlier ordinary fixed label
in those prefixes, and \(R_4(t)=0\)
by the original reverse causality.

At any actual outside signed head
before the fifth in reverse, all
other ordinary donors in its prefix
are fixed roots of \(q_m\), apart
from the earlier actual \(\theta\)
rows. Their contribution is exactly
that of \(\kappa q_m(z) N\ell\)
at this actual raw, independently
of whether one or both copies are
earlier in reverse. The linear
advance cannot see a future copy.
At the outside raw itself
\(v=\ell=0,d^\sharp\ne0\), so
\(\Psi_m(\xi)=0\) for its clock \(\xi\).
Its own label is not one of the four
proper labels: the original shared
proper mismatch heads are strictly
before \(i_1\) forward, and any
other outside head has a separate
nonproper numerical label. Different
outside heads have distinct labels,
by the actual single class off
\(\theta\), including the possible
origin head.

If **both** \(\theta\) copies are before
the fifth in reverse, sum their two
actual original comparisons with
these compensation terms. Their
ordinary primitive outputs and
\(\ell\) discrepancy cancel. The
actual \(d^\sharp\) pair total is
nonzero by their common nonzero \(w\)
and the true signed head pool. Thus
\(\Psi_m(z)=0\) for both tests. This
last root is not assumed when the
copies genuinely straddle the fifth.

## 2. Three common roots contradict the four true marks

If three distinct common roots
arise from these clauses, let
\(P\) be their monic cubic product.
Both \(\Psi_m/P\) are real polynomials
of degree at most one. None of the
three roots is one of the initial
four proper labels. Their four
actual measured comparisons therefore
give
\[
 Iq_6(t)\,(\Psi_5/P)(t)
                    - Iq_5(t)\,(\Psi_6/P)(t)=0 .
\]
This homogeneous four-variable
system has the four columns
\(Iq_5,t\,Iq_5,Iq_6,t\,Iq_6\) up
to ordering and signs. Its nonzero
determinant in the original fixed
clock field is certified below.
At least one quotient is nonzero:
the smallest positive of \(a,b,c,r\)
has \(I q_5(t)\ne0\) since \(q_5\)
has strict constant sign between
zero and that root. Its original
ratio \(D_t\ne0\) is paid.
The determinant contradicts the
nonzero pair of quotients.

Thus there are at most two
outside heads in any actual
straddle. If both copies precede
the fifth in reverse, their
added root \(z\) means there is
at most one. The proof neither
assumes nor concludes a zero
actual fifth diagonal.

## 3. Complete fixed arithmetic

The six normalized proper
Lobatto roots are those of
\(D_6=1-27x+225x^2-825x^3+1485x^4-1287x^5+429x^6\).
At each of \(1237,202751,202987\)
they are checked distinct,
nonzero and fully split with
unit leading coefficient.
The 30 choices consist of a
four-element set and either
remaining fifth clock.
The determinant is insensitive
to proper-row ordering except
its overall sign. Standard
mode uses FLINT polynomials and
modular Gaussian determinants.
Direct mode uses standard-library
coefficient multiplication, Horner
and signed permutation expansion,
and gives exactly the same
fixed determinant products.
All coefficients are integral at
the chosen fixed-clock places;
no original moving \(z,\xi\),
diagonal or amplitude is reduced.
That proves the original nonzero
determinant for all cases.
The sole parent pin replays the
actual ungauged ingress. No
compiler or approximate solver
is used.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
