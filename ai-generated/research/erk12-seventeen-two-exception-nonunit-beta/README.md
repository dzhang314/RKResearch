# Earlier amplitude release permits a nonunit sixteenth row

Starting from the real
[seventeen-stage ERK11 seed](../erk11-seventeen-double-real), keep its
first **eleven** physical rows. Release a single actual primitive
amplitude in row twelve and then change higher reads of rows twelve
and thirteen. There is a real strict fifteen-row bank with
**both fourth and third Beta exact through size eight** on the same
tableau. A strict sixteenth row at \(7/10\), not at 1, then has third
Beta exact through size nine. Both the normalized recurrence and an
independent unscaled ordinary rooted recursion check all 200 or
486 trees per stated output.

The older [fixed thirteen-row chain](../erk12-seventeen-release-graded-beta-chain)
needed a unit sixteenth row and was obstructed at its next shift. This
packet explicitly escapes that condition. It does not yet provide
second Beta through ten on seventeen, first Beta through eleven, or
an ordinary order-twelve tableau. The unrestricted real stage interval
does not change.

## 1. Actual early degrees of freedom

Use the seed's normalized derivative \(F_t\), Beta \(\ell_j\), nonzero
split s, and polynomial G. The six original active clocks before
stage twelve are \(0,z,r,a,b,d\); write \(R\) for their monic nodal
polynomial. The next two original active clocks are \(t,u\). On the
active sites the primitive of a child of size at most four is honest;
for a child of size five it is its nominal part plus \(H_i\varepsilon\),
with the same single original shape mode \(\varepsilon\). Originally
\(H=G\) except for difference s at u.

There is an actual linear row \(J_H\) on the first eight which is zero
through four and reads \(\varepsilon/5\) on a child of size five. This
is the [derivative-minus-evaluation actuator](../erk12-beta-old-head-two-mode):
differentiate the seed's actual tape \(hB(X/h)\), subtract the literal
eighth stage evaluation at r and divide by the nonzero derivative
factor of \(L_*\). The implementation equivalently solves the actual
eight-row low frame for this already well-defined functional. Given
\(U_\tau=|\tau|A F_\tau\), its required value is
\((2U_\tau(4)+U_\tau(5)-3e^{|\tau|})/|\tau|\) with \(e=c_4=c_5\).
Add \(\eta J_H,\ \eta=1/200\), to row twelve. Hence t is now a second
literal exception to G and no clock or input profile through five
changes.

The first eight physical rows span the true through-five input frame.
On the first eleven the through-six frame has rank eleven, verified by
a separated 11 by 11 original-tree minor with eight low and three
genuine size-six inputs. This same frame represents the ideal degree
five input model and \(\varepsilon\): on its six active labels the
model is ideal evaluation plus \(G\varepsilon\) in size six, while
\(E=2e_4^\top+e_5^\top\) reads \(3\,\operatorname{ev}_e+\varepsilon\)
with \(1-3G(e)\ne0\). Therefore the later active rows, whose through-six
input values still have the prescribed H model, add no new input
directions through six. On each of rows twelve and thirteen, taps
supported on first eleven and null through five can independently
control the three additional size-six incoming reads.

## 2. Exact scalar compatibility, not an approximate crossing

The new fourteenth clock is x and its marked amplitude difference
from G is \(\Delta_x\). On the three special sites \(t,u,x\), let
\(V_j=R(j)/\Delta_j\), with \(\Delta_t=\eta,\Delta_u=s\). Put
\[
 \begin{aligned}
 P&=(X-u)G,\quad L=\ell_5(P),\quad g_j=\ell_j(G),\\
 A_j&=\ell_j(R)+g_j V_u,\qquad
 B_j=\ell_j(XR)+u g_j V_u .
 \end{aligned}
\]
The original identities \(\ell_1P=\cdots=\ell_4P=0\), and \(L\ne0\),
are retained. Begin by fitting scalar degree six and H, CH on the
nine active sites of width fourteen: this gives unique rows \(q_5\),
\(r_4\), \(r_3\) for their respective Beta targets. Separately fit
scalar degree six and H on the old eight active sites to define
\(p_6\), and set the actual fourteenth row to
\((p_6-q_{5,\mathrm{old}} A_{13})/q_{5,x}\).

For the next scalar/mark space (scalar degree seven plus H, CH and
\(C^2H\)), use the three exceptional weights to solve the three
mark equations, and the six other weights to solve scalar degree
five. This leaves exactly the two scalar deficit reads at \(R,XR\).
For third Beta they are \(A_3,B_3\), because its exceptional mark
remainders at t,x vanish. For fourth Beta the adjusted deficits
are obtained from \(A_4,B_4\) by subtracting the t,x contributions,
with actual products
\[
       z_t=\frac{5L}{(t-u)(t-x)},\qquad
       z_x=\frac{5L}{(x-u)(x-t)}
\]
of the special ordinary weights with their amplitudes. Equating
the two deficit directions solves \(\Delta_x\) linearly after
clearing its nonzero denominator. Subtracting x times the first
deficit from the second gives their exact proportionality factor
\[
           \lambda(x)=\frac{B_3-xA_3}
              {B_4-xA_4-5L(V_t-V_u)/(t-u)} .
\]
Thus both next scalar/mark rules can share one genuine fifteenth
site and one H value there; \(\lambda\) is the ratio of their
physical new masses.

The remaining **true** high target is
\(\ell_4-\lambda\ell_5\) through size seven on the first thirteen
physical rows. To clear it algebraically, choose
\[
      \lambda_*=\frac{A_4}
                    {\ell_5(R)+g_5 V_u+L(V_t-V_u)/(t-u)}
\]
and solve the preceding Möbius formula for x at \(\lambda_*\).
Indeed, for the target \(\ell_4-\lambda\ell_5\) on the old eight
active sites, the H, CH conditions uniquely fix the weights
at t,u. The six other weights then fit degree five. Its one
extra moment at R is precisely the displayed equation for
\(\lambda_*\). Hence \(r_4-\lambda_*q_5\) has **exactly zero**
physical x weight, by uniqueness of the width-fourteen low
readout. This is the needed exact compatibility: a QR scout was
useful to locate the crossing but is not proof of any vanishing.

The resulting genuine clock interval is \(1.06581<x<1.06583\).
All denominator guards (including nonzero weights and actual
stage pivots) are checked at the certified old seed root using
outward arithmetic. No new algebraic root finder is needed.

## 3. Pay the actual adjoints and all original upper inputs

For \(j=3,4\), write \(r_jA_{14}=\ell_j^* p_6+
(r_{j,\mathrm{old}}-\ell_j^*q_{5,\mathrm{old}})A_{13}\), where
\(\ell_j^*=r_{j,x}/q_{5,x}\) is just a scalar in this formula.
Both outputs already pay their scalar and true flat through-seven
conditions. The remaining unaries over size six are paid by the
two row modifications from §1: on each of the three high
input directions solve the actual two-by-two matrix of
\(r_{j,i}-\ell_j^*q_{5,i}\) at physical i=12,13, j=3,4. These
tap changes are null through five and therefore do not change
any of the through-six stage profiles. The two references
\(r_3,r_4\) on width fourteen are now exactly true through seven
on all rooted trees. The original \(q_5\) also remains true.

Append the fifteenth row at \(y=3/5\) by the
[Beta adjoint extension](../erk12-seventeen-release-graded-beta-chain),
using \(r_4,q_5\) for the fourth-Beta weight \(q_4\).
The simultaneously available fifth-row-shift reference (third Beta
on width fifteen) is denoted \(r_3^+\). Its scalar and mark
constraints use \(r_3,r_4\) under the same transfer; their two
deficits were made proportional, so its H value at y agrees
with the actual field for \(q_4\). The full profiles are checked
next rather than inferred merely from those moment constraints.

On the true size-seven and smaller inputs,
\(r_3^+ A_{15}=\lambda_* q_5+(r_3-\lambda_*r_4) A_{14}\), as
literal rows. The identity follows by cancelling the y entry
with \(\lambda_*q_4\): the remaining weights on width fourteen
are the unique degree-six plus H, CH rule for
\(\ell_3-\lambda_*\ell_4\). Set \(d=r_3-\lambda_*r_4\),
\(k=d_x/q_{5,x}\ne0\), and \(v=d_{\rm old}-kq_{5,\rm old}\).
Thus the second term is \(k p_6+v A_{13}\). Replace the provisional
\(p_6\) by
\[
                     p_6'=\frac{(r_4-\lambda_*q_5)_{\rm old}
                                           -vA_{13}}{k}.
\]
This changes p6 only by an **actual through-six null row**:
the right side gives the same required \(\ell_4-\lambda_*\ell_5\)
already paid through six by the preceding two adjoint solves.
Reconstruct rows fourteen and fifteen with this p6. Now
\(r_3^+ A_{15}\) pays the full \(\ell_4\) through seven,
including every top unary shape. The leaf transfer
\(r_3^+(C-yI)=(1-y)r_3-4r_4\), with both references true through
seven, pays every nonunary through size eight by the standard
small-child reduction. This proves the true companion third
Beta output, not just one small post-fit residual.

Finally apply the guarded extension with \(r_3^+\) and \(q_4\)
at new clock \(7/10\). This yields the actual third-Beta
\(q_3\) through nine, with nonzero new mass about
\(-2.78078930982\). The old upper obstruction that forced a unit
clock depended on keeping the first thirteen rows and does not
apply after this true earlier release.

## Replay and scope

Use Python 3 and python-flint. RK_RESEARCH_DIR points to the
published research directory. The exact previous real root is
refined by its previously checked contraction, keeping the
original real embedding. All algebraic coefficient prescriptions
are in core.py and verify.py. In addition to the normalized tests,
the checker uses independent tree enumeration by leaf grafts
and the unnormalized ordinary RK tree recurrence for the 200
third/fourth Beta and 486 third Beta equalities.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
