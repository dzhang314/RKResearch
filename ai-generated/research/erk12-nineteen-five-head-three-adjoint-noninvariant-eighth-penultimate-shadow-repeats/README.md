# The penultimate shadow cannot support a nearby fixed-clock head repeat

**Result.** Retain the original protected real strict nineteen-stage
ordinary rooted ERK12 full-spread solitary flags
\((f_5,f_6;r,q)=(5,7;5,3)\), \(F_6=F_5+CF_5\), \(d\in U\),
\(bA=bY,\ (bA)_{18}\ne0\), \(\dim L_4=4,\ \dim L_5=5\),
and \(\dim E_8=17,\ E_8\ne\mathcal H=K^\perp\).
In the late chart with the earlier local redundancy at physical
16 and the fifth fixed failure at 17, the following are impossible:

* Seven heads visible before the fourth failure at 14, with the
  missing head at 15 sharing that fourth clock, **even if** 16
  has the same clock.
* Eight heads visible before the fourth failure at 15, with a
  new head at 14 sharing either the fourth or fifth clock.

The earlier [latest-shadow proof](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-latest-shadow-repeats/README.md)
gives both restrictions in the opposite order, with redundancy
at 17. The original real ERK12 interval remains **19–21**.
Neither this result nor its companion excludes a distinct new
head, or the third failure at 14 in the eight-visible case.

Use true rooted grades (size minus one), original \(Y=I-C\),
\(h=2bYA-bY^2,\ \eta=Y_{18}\ne0,\ g=hA\), and
\(\widehat b=b+h/\eta^2\). The
[late timing](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-late-head-timing/README.md)
and [distinct fifth clock](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-fifth-clock-distinct/README.md)
give the stated physical positions, including the no-repeat of
the fifth when the missing head is at 15. Write \(a=Y_{16}\),
\(u=Y_{17}\), with \(a\ne0,\ u>0,\ a\ne u\). Let \(r\in K\)
be the actual normalized local redundancy row at 16:
it is supported through 16 at the single reflected clock \(a\)
and has read one at 16. The other \(K\)-direction is \(h\),
whose 18-read is nonzero, and \(g_{18}=g_{19}=0\).

Use the original fixed-failure comparison \(b^*\) of the
[reflected detector](../erk12-nineteen-neutral-reverse-failure-detector/README.md).
It has zero read at 16 because that coordinate comes after
the fourth failure and is not at the fifth's clock; the
endpoint scores have only literal 1 and 19 support.
In particular \(\widehat b=b^*+\widehat b_{16}r\),
and (as \(\widehat b_{17}=b^*_{17}\ne0\)) the last true
quadratic marked identity is at reflected scale \(u\):
\[
 \Delta_X(\widehat b)=g/\eta,\qquad
 \Delta_{X(X-2u/3)}(\widehat b)=0,\qquad
 \Delta_P(\rho)\coloneqq \rho P(Y)A-\rho(JP)(Y).                 \tag{1}
\]
Here \(JP\) is the primitive from zero. The coefficient \(2u/3\)
is the actual strict read at 17 of the genuine identity (3) of
the [noninvariant ingress](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-late-raw-unit/README.md).
These are test rows on the original strict matrix, not ordinary
outputs for a modified tableau.

## 1. Exactly which shadow-corrected equations are pointwise

Put \(s_0=g-g_{16}r\). Its 16,18,19 reads vanish. The fifth's
actual last coefficient gives \(s_{0,17}=g_{17}=
-\eta\widehat b_{17}u^2/2\ne0\) from (1).
Recall \(L_4=K+gP_1(Y)\), \(L_5=K+gP_2(Y)\). A true row
of either space with zero 18-read has no \(h\)-term, so
on \(\mathcal H\) it acts as \(s_0\) times a polynomial
of the respective degree. A row also having zero 16-read
has that form **pointwise**: its \(r\)-coefficient must be
minus \(g_{16}\) times the head polynomial at \(a\);
use \(rY=ar\). The weaker, on-\(\mathcal H\) statement
is needed below for rows with a possibly nonzero 16-read.

The rows \(s_0\) and \(s_0Y\) belong to true \(L_4\)
because \(g\in L_3\), \(gY\in L_4\), and \(rY=ar\)
with \(r\in L_4\). Hence
\[
            s_0 A\big|_{\mathcal H}=
                   (s_0 G(Y))\big|_{\mathcal H},\qquad
           (s_0(Y-uI))A=s_0 H(Y),\qquad G,H\in P_2 .           \tag{2}
\]
The first true advance has zero 18-read by strictness.
For the second, all 16 through 19 donor coefficients
are zero after the mark, so the advance has zero reads
at 16 and 18 and the exact pointwise conclusion applies.
No equality for individual 16-reads of the first row
is asserted.

Let \(P_2=X(X-a),\ P_3=X(X-a)(X-u)\).
On actual \(\mathcal H\) we have
\[
      \Delta_{P_2}(b^*)\big|_{\mathcal H}
          =\frac{2u/3-a}{\eta}s_0\big|_{\mathcal H},\qquad
      \Delta_{P_3}(b^*)\big|_{\mathcal H}
                         =(s_0 L(Y))\big|_{\mathcal H},
                  \quad L\in P_1 .                            \tag{3}
\]
Indeed both advancing rows for \(b^*\) and \(\widehat b\)
are identical since both polynomials vanish at \(a\).
The nonadvancing differences are in \(K\), hence vanish
on \(\mathcal H\). For \(P_2\), (1) gives the asserted
constant head factor. For \(P_3\), its primitive seed
with \(b\) lies in true \(L_4\); the advancing correction
from \(b\) is the actual one-step advance of \(h P_3(Y)/\eta^2\)
in \(L_3\) since \(hY=\eta h\). The nonadvancing correction
lies in invariant \(K\subset L_4\), and \(\Delta_{P_3}(b^*)\)
has zero 18-read because the sole terminal coefficient is
killed by the two zero marks at unit. This proves the
affine form on \(\mathcal H\) with the genuine grade cap.

## 2. Common physical cancellation in every claimed repeat

In the seven-visible case take the actual localized head
\(x\in\mathcal G\) starting at 15, and in the eight-visible
case take the actual last-head comparison \(x\in\mathcal G\)
starting at 14. In each case its clock is not the already
visible \(p\); its earliest head read is nonzero, \(b^*x=0\)
and \(s_0 x=gx\ne0\) by the original neutral head census.
These comparisons use the original supported localized
head, not a later projected substitute.
Let \(z\) be the localized \(z_4\) or \(z_5\) of the
fixed failure whose clock is alleged the same, and denote
their common nonunit reflected clock by \(v>0\).
Thus \(x,z\in\mathcal H\) are supported from physical 14
or later, at the same clock; \(b^*z\) is its nonzero fixed
pool. Subsequent reads on that clock, at 16 or 18 for example,
are retained.

In the seven-visible repeat \(v=Y_{14}=Y_{15}\ne u\)
by the established distinct fixed failure clocks.
Since \(x\) starts at 15 and 16,18,19 have zero \(s_0\)-reads,
its only \(s_0\)-read is at 15, which proves \(s_{0,15}\ne0\).
In the eight-visible cases use \(z_4\) for this nonvanishing:
it starts at 15 and its clock differs from the fifth;
\(s_0 z_4=g z_4\ne0\). Thus \(s_{0,15}\ne0\) also then,
even when the requested \(z\) is \(z_5\).
Always \(Y_{15}\ne u\). The advancing row
\((s_0(Y-uI))A\) is supported through 14, since the
16 through 19 marked donor reads are zero. If the common
repeat is at \(v=Y_{15}\), equation (2) at 15 gives \(H(v)=0\)
because \(s_{0,15}\ne0\). If \(v=u\) (the fifth in the
eight-visible case), evaluation at 17 gives \(H(u)=0\)
because \(s_{0,17}\ne0\). In either case evaluating the
same genuine pointwise row at 14 leaves just
\(s_{0,15}(Y_{15}-u)A_{15,14}=0\); hence \(A_{15,14}=0\).

For either localized input \(e=x\) or \(e=z\), now
\((Ae)_{15}=A_{15,14}e_{14}=0\), while
\((Ae)_{14}=0\) by its support. Accordingly the only
possible nonzero contribution to \(s_0 A e\) is from
literal 17. The inputs themselves may have nonzero
16-reads; those remain among the **sources** of \((Ae)_{17}\).
Using (2) on \(\mathcal H\),
\[
               s_{0,17}(A e)_{17}=G(v)s_0 e .
\]
The corresponding true advancing marked scores in (3)
read only literal 17, as the auxiliary 16 coefficient is
zero and the unit mark is zero. The cubic \(P_3(u)=0\)
kills even that. For each of \(P_2,P_3\), (3) therefore
gives \(JP_i(v)b^* e=k_i s_0e\) with a common scalar
\(k_i\) for \(e=x,z\); for \(P_2\) the advancing coefficient
is \(b^*_{17} P_2(u)G(v)/s_{0,17}\), regardless of whether
\(2u/3-a=0\). With \(e=x\) this forces \(k_i=0\), and with
\(e=z\) it forces \(JP_i(v)=0\).

However \(JP_2(v)=0\) with \(v>0\) gives \(a=2v/3\);
under that equality \(JP_3(v)=v^4/36\), nonzero.
This proves all the listed cases, including the same-clock
pairing when \(v=a\), without incorrectly applying a
pointwise row equality at the penultimate shadow.

The proof is written exact grade and support algebra. The
only scalar simplification is exhibited explicitly; no
numerical search, characteristic-zero reduction or Lean
build is required.
