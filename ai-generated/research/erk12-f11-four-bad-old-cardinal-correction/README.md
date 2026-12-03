# The old-cardinal term restores full eligible rank in the four-bad F11 chart

This corrects the old-site differentiation in the
[bad-old alignment note](../erk12-f11-four-bad-old-root-alignment).
The scalar numerator at a literal old site is **not** the
numerator evaluated at a raw site. Accounting for the missing
old-cardinal term rules out the suggested rank-drop escape.
It does not imply that a projected Radau fibre has no real
roots: that projected equation is not a necessary test here.

## Exact scope and consequence

Consider the strict eleven-forward plus eight-raw real attachment
of the [four-bad construction](../erk12-f11-four-bad-aligned-order10).
The following are the required hypotheses, not conclusions about an
arbitrary nineteen-stage tableau:

* The eleven forward rows have full actual profile rank through
  size six, a decoder \(D:\mathbb R^{11}\to\mathcal P_5\) true
  through six, and five literal evaluation rows on arbitrary input
  at \(0\) and four distinct nonzero old clocks \(s\).
  The origin is the literal truthful primitive. At each of the
  four other sites the primitive discrepancy is
  \(I_sD-A_s=\sum_\alpha\mu_s^\alpha q_\alpha\) in two actual
  contrasts. The four vectors \(\mu_s\in\mathbb R^2\) are pairwise
  independent. The \(q_\alpha\) kill all forward profiles through
  five and their literal joint rank on size-six profiles is two.
  The actual safe size-seven source span (all immediate children
  of size at most five) has rank two.
* The raw rows have the literal attachment
  \((I-BE)D+\sum_\alpha U^\alpha q_\alpha\) on the forward
  rows, with strictly chronological raw taps \(B\). Here
  \(I D\) uses each physical receiving primitive and \(E D\)
  the raw evaluation of the forward decoder. All eight raw
  clocks \(c_i\) are distinct and avoid the five old evaluation
  sites; all eight individual raw output weights \(\lambda_i\)
  are nonzero. Signed output weights and exterior clocks are allowed.

If this attachment had ordinary order twelve, its actual first
primitive row would be canonical by the
[forced-first proof](../erk12-f11-four-bad-forced-first-row).
The second deviation then has a nonzero cofactor \(p\) of degree
at most two, with one zero at the live terminal raw clock 1.
For every possible second-root position the actual eligible ranks
through sizes \(7,8,9,10\) are \(4,5,6,7\).
The [other root positions](../erk12-f11-four-bad-marked-rank-recovery)
and the [actual tail obstruction](../erk12-f11-four-bad-order12-tail-collision)
therefore combine with the result below to exclude ordinary order
twelve in this **guarded attachment**. This does not exclude
repeated raw sites, raw-old contacts, dark raw weights, non-full
heads, or other attachment geometries. There is no global bound
change.

## 1. The original safe and paired spaces

Write \(L(Y)=\prod_s(Y-s)\), \(K_5(Y)=YL(Y)\), and
\(N(Y)=\prod_i(Y-c_i)\). For an eligible bottom tree all immediate
children have size at most six. Define the original source at the
raw rows to be \(f_t=Eh_t+e_t\), where \(h_t\) is the nominal
derivative polynomial minus \(D\) of the actual old profile, and
\(e_t\) is the actual raw stage deviation. For a safe tree \(e_t=0\)
and \(h_t\) vanishes at all five actual evaluation sites.
Successively adding a leaf to the root propagates the safe span:
\[
 h_{t\#\bullet}-Xh_t=XD\Phi_{t,F}-DC_F\Phi_{t,F}\in K_5\mathcal P_1.
\]
Here the degree is at most six and the five evaluation equalities
hold on arbitrary columns. The difference is therefore already in
the original rank-two safe size-seven span. Induction gives the
whole \(K_5\mathcal P_{n-6}\) through size \(n\).

In an eligible nonsafe tree of size at most twelve, there is at
most one size-six child \(u\) (two would spend thirteen vertices
including the root). The remaining children give a nominal
multiple of \(X^m\), \(m=|t|-7\). The original raw deviation comes
from the two actual \(C^mU^\alpha q_\alpha(\Phi_{u,F})\) reads,
while the values of \(h_t\) at the four bad sites come from
\(s^m\mu_s^\alpha q_\alpha(\Phi_{u,F})\), with the same nominal
factor. Thus the exact eligible space through \(n\) is spanned by
\[
 E(K_5\mathcal P_{n-6}),\quad
 C^m U^\alpha+\sum_s s^m\mu_s^\alpha E\ell_s
 \quad(\alpha=1,2,\ 0\le m\le n-7),\qquad
 \ell_s(X)=\frac{K_5(X)}{(X-s)K_5'(s)} .
\]
For the converse span containment take the original tree with
one size-six child and \(m\) leaf children and subtract its
actual safe remainder. The genuine size-six contrast rank gives
both mode columns separately. No model-only rank is used.

Full forward profile rank through six forces the old weight row
to be the decoder read of the scalar residual
\(f\mapsto\int_0^1 f-\lambda E f\) on \(\mathcal P_5\).
Safe order through twelve annihilates \(K_5\mathcal P_6\) in
that scalar residual. Remainder interpolation therefore supports
the old weight precisely on the five literal evaluation sites and
gives scalar exactness on \(\mathcal P_{11}\). Some old weights
may be zero. The original marked/primitive and pure read
reductions then give the polynomials \(P_\alpha,Q_\alpha\)
of the [marked-rank proof](../erk12-f11-four-bad-marked-rank-recovery);
only the case \(p=(X-1)(X-z)\) with \(z\) a literal bad old site
is treated below.

## 2. Cardinal identity and the corrected derivative

Let \(L=(X-z)L_3\), \(w=X(1-X)\), and define the actual divided integrals
\[
 A_N(Y)=\xi+\int_0^1 K_5(X)\frac{N(X)-N(Y)}{X-Y}\,dX,\qquad
 A_{Q_\alpha}(Y)=\int_0^1 K_5(X)
                  \frac{Q_\alpha(X)-Q_\alpha(Y)}{X-Y}\,dX .
\]
The original equations used here are
\[
 Q_\alpha A_N-NA_{Q_\alpha}=pP_\alpha,\quad
 Q_\alpha(s)=-p(s)\mu_s^\alpha/s,\quad
 P_\alpha(s)=-b_s\mu_s^\alpha L'(s)N(s),\quad
 \int_0^1\ell_sQ_\alpha=0.
\]
The at-most-seven-degree Bezout identity holds by equality of all
eight original raw interpolants. At a raw site \(A_N(c_i)\)
is \(G_i=\lambda_iK_5(c_i)N'(c_i)\ne0\).
At the old site \(z\), the actual scalar rule gives instead
\[
 G_z\coloneqq b_zK_5'(z)N(z)
     = A_N(z)+N(z)I_z,\qquad
 I_z\coloneqq\int_0^1 X L_3(X)\,dX .                         \tag{1}
\]
Indeed the cardinal of the thirteen sites at \(z\) is the
scalar-normalized polynomial \(K_5(X)N(X)/(X-z)\).
Its leading coefficient gives the same \(\xi\) term as at
every other site. Splitting \(N(X)=(N(X)-N(z))+N(z)\) gives
(1), including the **plus** sign. There is no division by
\(b_z\).

At the live raw terminal and at the bad old site the original
equations give \(Q_\alpha(1)=Q_\alpha(z)=0\), so
\(Q_\alpha=pS_\alpha\) with \(S_\alpha\in\mathcal P_5\).
The two \(S_\alpha\) are independent because at any two other
bad sites their values are \(-\mu_s^\alpha/s\), with an
invertible actual pair. The original four \(\ell_s\)
identities imply
\[
 S_\alpha\perp w(X-z)\mathcal P_3
\]
(the four cubics \(L/(X-s)\) form a basis). Put
\(E_\alpha=S_\alpha(z)+\mu_z^\alpha/z\).
The exact old pure equation is
\(P_\alpha(z)=(S_\alpha(z)-E_\alpha)G_z\).
Also \(A_{Q_\alpha}(z)=0\) by the original
orthogonality tested on \(L_3\). Differentiating the
literal Bezout identity at the simple root gives
\[
 p'(z)(S_\alpha(z)-E_\alpha)G_z
     =p'(z)S_\alpha(z) A_N(z)-N(z)A_{Q_\alpha}'(z),
 \qquad p'(z)=z-1.
\]
The independently differentiated divided kernel gives
\[
 A_{Q_\alpha}'(z)
      =-\int_0^1 w L_3 S_\alpha - (z-1)S_\alpha(z)I_z.
\]
Substituting (1) cancels both \(I_z\) terms and, since
\(N(z),L_3(z)\ne0\), yields the signed identity
\[
       \int_0^1 w S_\alpha
               =-(z-1)b_z z\,E_\alpha .                  \tag{2}
\]
In this step replace \(L_3(X)\) by \(L_3(z)\) inside the
first integral by the same orthogonality, then use
\(K_5'(z)=zL_3(z)\). Thus the former projected Radau
gate is not part of the original equations.

If \(b_z=0\), equation (2) would give two independent
polynomials in \(\mathcal P_5\) orthogonal to
\(w\mathcal P_4\), since \(1,(X-z)\mathcal P_3\) span
\(\mathcal P_4\). This is impossible by the positive
continuous \(w\) inner product. The same contradiction
holds if both \(E_\alpha=0\). Actual order accordingly
forces \(b_z\ne0\) and an **actual nonzero mismatch**.
Moreover the two \(S_\alpha\) span all of
\((w(X-z)\mathcal P_3)^\perp\cap\mathcal P_5\).
That space has dimension two: the dual on
\(\mathcal P_3\) is injective by testing against
\((X-z)f\) with positive \(\int w(X-z)^2 f^2\).
It contains the monic \(w\)-orthogonal \(J_5\).
The corresponding actual combination has mismatch
\(E_*=0\) by (2).

## 3. Actual rank recovery, with the zero mark alone

Take an eligible null covector through size \(n=7,8,9,10\).
The true safe span gives entries
\(r(c_i)/(K_5(c_i)N'(c_i))\) with \(r\in\mathcal P_{12-n}\).
The two original zero marks give the pairings
\[
 \sum_i\frac{r(c_i)P_\alpha(c_i)}{L(c_i)G_i N'(c_i)}
       -\sum_s\frac{r(s)\mu_s^\alpha}{K_5'(s)N(s)} .
\]
This follows by applying the raw cardinal identity to \(r\)
at each old site. Away from the two exceptional sites \(1,z\),
the summands are exactly the twelve-site leading interpolation
formula for \(rS_\alpha\) (the raw sites plus four bad old
sites). Its degree is at most ten, hence the sum is zero.
At \(z\) the difference from that formula is
\(-r(z)E_\alpha/(L_3(z)N(z))\). At raw terminal 1 it is
\(r(1)(P_\alpha(1)-G_7S_\alpha(1))/(L(1)G_7 N'(1))\).

Use first \(S_*=J_5\), whose old mismatch is zero. The true
terminal spike of the marked-rank proof is
\[
        P_*(1)-G_7 J_5(1)
              =-N'(1)L(1)\int_0^1 XJ_5\ne0.
\]
Here the last integral is nonzero because
\(J_5(1)\int XJ_5=\int XJ_5^2>0\); the difference after
subtracting \(J_5(1)\) is divisible by \(X-1\) and tests a
polynomial of degree at most four against \(wJ_5\).
Thus the first actual zero mark forces \(r(1)=0\).
Choose now a physical mode with \(E_\alpha\ne0\); its
zero mark forces \(r(z)=0\). In particular no genuine
positive mark is needed at size seven.

Conversely any \(r\) with these two zeros kills all the
available exact marks: both exceptional contributions vanish,
and each cardinal test has degree
\(m+\deg r+\deg S_\alpha\le(n-7)+(12-n)+5=10\).
The annihilator is exactly
\(p\mathcal P_{10-n}/(K_5N')\) on the literal raw nodes.
Thus the eligible ranks are \(4,5,6,7\), and the existing
actual tail proof applies. This argument uses neither a
positive scalar mesh nor any proposed free-\(\sigma\) root.

## Independent exact replay

Python 3 and SymPy; set RK_RESEARCH_DIR for an out-of-tree
replay. The symbolic check uses arbitrary old nodal coefficients,
a generic monic degree-eight raw nodal polynomial, two separate
exact divided-kernel evaluations, and the true old cardinal
formula before the signed cancellation. The finite cardinal
test uses distinct signed/exterior nodes and also verifies the
terminal Jacobi constant. The rank claims follow from the exact
identities above, not numerical rank tests.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
