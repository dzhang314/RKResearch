# Complete late exclusion with a genuine head at 13 and third at 14

**Result.** Retain the real strict width-nineteen ordinary rooted
ERK12 protected solitary full-spread noninvariant hypotheses
\[
 (f_5,f_6;r,q)=(5,7;5,3),\quad F_6=F_5+CF_5,\quad d\in U,\quad
 bA=bY,\quad(bA)_{18}\ne0,\quad
 \dim L_4=4,\quad\dim L_5=5,\quad
 \dim E_8=17,\quad E_8\ne\mathcal H=K^\perp.
\]
Assume the other redundancy is late at original \(j=16\)
or \(17\), with fourth and third positive fixed failures
at 15 and 14. If physical 13 is a genuine new head,
the tableau is impossible, for either physical order
and regardless of its shadow clock or actual tap at
\((15,14)\). This is complementary to the
[complete second-at-13 proof](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-second-thirteen-complete/README.md),
not an unrestricted width-nineteen exclusion.

## 1. The actual 13-head forces one signed sum

Use the true retained rows \(s,\beta=b^*/\mu\), numerical
clock \(D=Y/u\), and the strict auxiliary comparison
\(A^\flat\) from
[§1 of the previous proof](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-second-thirteen-complete/README.md#1-the-actual-marked-equations-after-one-auxiliary-cancellation).
That cancellation applies for any actual magnitude of
the third-to-fourth tap and uses no claim of preserved
rooted order. The original retained initial three
fixed donors \(m,15,14\) have clocks \(1,w,z\) and
normalized ratios \(1,R,Z\), all nonzero.
The two relevant row formulas are
\[
    (\beta P(D)-P(1)s)A^\flat=\beta(JP)(D)-sI_P(D)
        \quad(P\in XP_3),\qquad s(D-I)A^\flat=0 ,
                                                               \tag{1}
\]
where \(I_P\) is the interpolation of
\(JP(1),RJP(w),ZJP(z)\) on \(1,w,z\).
In the basis \(P=X,Q=X(X-1),B=X(X-1)(X-w),
F=X(X-1)(X-w)(X-z)\) plus the clock mark, use the
same donor and recipient columns \(v(x,\rho),u(x,\rho)\)
defined in that proof.

Consider the actual head column localized at its
normalized clock \(x=Y_{13}/u\) and supported starting
at 13. Its \(s\)-read is nonzero and its true pooled
\(\beta\)-read vanishes. Hence \(u(x,0)\) is in the span
of \(v(w,R),v(z,Z)\) by (1) and strictness; the fifth
and literal terminal donor inputs are zero. In
particular its \(F\)-component gives \(I_F(x)=0\),
since both \(F\)-donors vanish. The fixed guards
\(JF(1),JF(w),JF(z)\ne0\) in §4 and \(R,Z\ne0\)
then show \(x\notin\{1,w,z\}\).
Consequently the actual \(s_{13}\) is nonzero:
no other later retained coordinate of that clock
can read \(s\). Also \(b^*_{13}=0\), since later
fixed scores are all at different clocks and both
endpoints carry only their literal first and last
scores. This holds even if the head clock matches
an earlier fixed failure or an endpoint. Thus
\(v(x,0)=(-1,0,0,0,x-1)^{\mathsf T}\) is the actual
next-row donor at physical 13. There is no premise
about its individual ordinary weight \(b_{13}\).

Write \(V=(z-1)v(w,R)-(w-1)v(z,Z)\). The zero
marked component now gives \(u(x,0)=\lambda V\)
for some actual \(\lambda\). Here \(\lambda\ne0\):
in the primitive monomial rows \(X,X^2,X^3\),
after scaling component \(k\) by \(k+1\), the first
three entries of \(u(x,0)\) are
\[
          -\sum_{c=1,w,z}\lambda_c(x)d_c(1,c,c^2)^{\mathsf T},
 \qquad d_1=1,\ d_w=Rw^2,\ d_z=Zz^2 .
\]
The three Vandermonde columns are independent,
each \(d_c\ne0\), and the cardinal values sum to 1.
This proves that \(u(x,0)\ne0\) without a score sign.

Use the genuine degree-four mark \(P_*\in XP_3\)
with primitive
\[
                       JP_*(X)=X^2(X-1)(X-w)(X-z).
\]
Its interpolation \(I_{P_*}\) is identically zero,
so (1) at the actual head makes the \(P_*\)-component
of \(V\) zero. In the donor sum, that component is
\[
  (z-1)\{RP_*(w)-P_*(1)\}-(w-1)\{ZP_*(z)-P_*(1)\}
    =(w-1)(z-1)(w-z)(1+Rw^2+Zz^2).
\]
The derivative formula for \(P_*\) gives the equality,
including the constant term \(P_*(1)=(w-1)(z-1)\).
Thus
\[
                 \gamma=Rw^2,\qquad Zz^2=\delta=-1-\gamma .
                                                               \tag{2}
\]
Both \(\gamma,\delta\) are genuinely nonzero.

## 2. An exact cubic and the solved head clock

In the scaled primitive monomial rows of §1 write
\(v_k^\sharp=(k+1)\{(z-1)(Rw^k-1)-(w-1)(Zz^k-1)\}\)
for \(k=1,2,3\), the first three entries of \(V\) in
that row basis. Let \(m_c\) be the unique coefficient
in the Vandermonde expansion
\[
       (v_1^\sharp,v_2^\sharp,v_3^\sharp)^{\mathsf T}
                     =\sum_{c=1,w,z}m_c(1,c,c^2)^{\mathsf T}.
\]
Equivalently \(m_c\) is the dot product of the
constant, linear, quadratic coefficients of
\(\lambda_c\) with \((v_1^\sharp,v_2^\sharp,v_3^\sharp)\).
Each \(m_c\) is affine in the true \(\gamma\) by (2).
The actual \(u(x,0)=\lambda V\) gives
\(d_c\lambda_c(x)=-\lambda m_c\).
For \(\ell=0,1,2\) set
\[
 D_\ell=m_1\gamma\delta+w^\ell m_w\delta+z^\ell m_z\gamma .
\]
Summing the three equations against \(c^\ell/d_c\)
gives \(x^\ell=-\lambda D_\ell/(\gamma\delta)\),
since cardinal interpolation reproduces each of these
three powers. Thus \(D_0\ne0\), \(x=D_1/D_0\), and
\(D_0D_2-D_1^2=0\). Expanding this last identity gives
\[
 D_0D_2-D_1^2=\gamma\delta\,\chi(\gamma),\qquad
 \chi(\gamma)=(w-1)^2m_1m_w\delta
              +(z-1)^2m_1m_z\gamma+(z-w)^2m_wm_z .
                                                               \tag{3}
\]
The actual \(\gamma\) therefore satisfies this cubic.
The leading coefficient in degree three is a unit
at either of the checked primes in every orientation.
No chosen algebraic root has been assumed for the real
tableau.

## 3. The two genuine physical-12 tests

By the literal prefix and solitary chronology of
the preceding proof, the first 14 actual coordinate
reads on \(\mathcal H\) are independent, and both
invariant core directions are already visible through
5. Stage 12 is therefore either the second fixed
failure or another new head. Its only nonzero test
donors in (1) are \(v(w,R),v(z,Z),v(x,0)\).
For a recipient at comparison clock \(y\) of ratio
\(\rho\), put \(H_P=\rho JP(y)-I_P(y)\). Necessarily
\(H_F=0\), since all three donor \(F\)-inputs vanish.
The triangular \(B,Q\) equations give the actual
advancing coefficients
\[
                 t_z=\frac{H_B}{Z B(z)},\qquad
                 t_w=\frac{H_Q-Z Q(z)t_z}{R Q(w)} .
\]
Using the literal third donor \(v(x,0)\), eliminate
its coefficient between the \(X\) and clock-mark
rows. The result is the genuine necessity
\[
 E(y,\rho)=(x-1)\{H_X-(Rw-1)t_w-(Zz-1)t_z\}
                      -(w-1)t_w-(z-1)t_z=0 .                  \tag{4}
\]
Indeed the head donor has \(X\)-input \(-1\) and
marked input \(x-1\). This is not a re-evaluation
of the old \(F\)-equation.

If 12 is the second fixed failure, its localized
fixed detector gives nonzero \(s\) as usual, and its
normalized fixed clock \(y\) is either unused fixed
root. Its actual allowed ratio is \(I_F(y)/JF(y)\)
from \(H_F=0\), with \(JF(y)\ne0\). This does not assume
\(y\ne x\). The residue of the genuine equation (4)
is nonzero at every algebraic root of the cubic
for both choices of the fixed \(y\), by §4.

If 12 is another new head, use its actual localized
column supported starting at 12, of nonzero \(s\)-read
and zero pooled \(b^*\)-read, so \(\rho=0\). It is a
new **distinct** head clock \(y\ne x\): the carrier
has one head feature per clock modulo the two
invariant core reads, and both core reads occurred
through 5. An independent fixed feature on an old
head's clock would instead be the fixed failure case.
There is no further exclusion of \(y=0\) or of other
clock coincidences. The two true necessities
\(-I_F(y)=E(y,0)=0\) have degree at most two in this
unknown \(y\). They vanish also at \(y=x\) in the
actual coefficient field: the actual head at 13
has \(H_F=0\) and its original \(w,z\) taps already
satisfy \(H_X=(Rw-1)t_w+(Zz-1)t_z\) and
\((w-1)t_w+(z-1)t_z=0\). Thus both synthetic
quotients by \(y-x\) must vanish at the genuine
\(y\ne x\). Compute each quotient of \(f_0+f_1 y+f_2 y^2\)
as \(f_2 y+f_1+x f_2\); this computation makes
sense even if the original quadratic leader is
zero. The padded \(1,1\) determinant of these
linear quotients must vanish. The equality of
their original remainders follows from the actual
13-equations, not from a modular factorization.

## 4. Exact arithmetic and the original-field lift

[replay.py](replay.py) uses the pure standard-library
arithmetic of the linked companion packet. It
checks all 60 ordered triples of distinct reflected
fixed roots before normalizing \(1,w,z\), all 120
second-at-12 choices, and all 60 two-head determinants
over the whole residue quotient by (3).
It verifies every fixed divisor, including the
four primitive \(JF\) guards in both relevant cases,
and full cubic degree in each orientation.
The guarded unit tests on the cubic are
\(\gamma,\delta,D_0,D_1-D_0,D_1-wD_0,D_1-zD_0\).
The first three suffice for the rational substitution,
and the last three check the three head/fixed
distinctions on the entire quotient.
The products of the guard resultants, the fixed
gates, the two-head gate, and the cubic leading
coefficient are
\[
           (1025,689,1086,673)\pmod{1373},\qquad
           (763,863,132,384)\pmod{1489}.
\]
Each individual factor is nonzero.

At a place over either split prime in the original
fixed splitting field, 132 and \(u\) are units and
the five fixed roots are integral with distinct
reductions. Thus all original ordered choices are
covered. All fixed denominators and the leading
cubic coefficient are units. The real \(\gamma\),
as a root of the cubic, is algebraic and integral
at every extending place, because at negative
valuation only the leading term could have minimal
valuation. Its residue in the extension is one of
the cubic roots, and every asserted guard is a unit
there by the exact coprimeness tests. This makes
\(x=D_1/D_0\), the original score ratios and all
coefficients of the last two tests integral and
compatible with reduction. A zero characteristic-zero
gate would give zero at that very cubic root,
contrary to the checks. The unknown second head
clock itself is never reduced, and neither residue
test infers a real exclusion from a missing
finite-field point.

Run `python -B ai-generated/research/erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-head-thirteen-complete/replay.py`
after applying the companion fixed-second packet.
This is an exact written chart proof and standalone
arithmetic replay, not a native Lean tableau proof
or a new unrestricted stage bound.
