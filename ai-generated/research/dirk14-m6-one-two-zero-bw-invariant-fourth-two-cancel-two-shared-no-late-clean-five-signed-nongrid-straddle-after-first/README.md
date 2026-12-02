# Real DIRK14 M6 (1,2): a no-outside signed nongrid straddle needs a real tap to the first proper row

**Exact scope.** Use the original real width-19 order-14
DIRK [ungauged signed nongrid ingress](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-clean-five-signed-nongrid-raw-ingress/README.md),
with full \(E_{11}\), original M6 \((1,2)\),
\(F_4=U_f\), zero numerical \(bw\) pools,
\(h=e=2\) with original mismatch and distinct
reverse-clock guards, and the genuine no-late
five-row tail \(i_3=15\) imposed separately.
There is no lower raw-support assumption.
The nongrid \(\theta\) copies have original
opposite nonzero ordinary weights and straddle
\(p<i_2<j<i_3\). Assume **no outside d-live head
between \(j\) and \(i_2\)** in reverse. The earlier
ingress already rules out an outside head before
\(j\) in reverse. A head after \(i_2\) in reverse is
not excluded or used. This scope is impossible
if \(i_1<p\), or more generally if the actual first
proper tap \(A_{i_1,p}=0\). Thus any no-outside
straddle must have \(p<i_1\) and that actual tap
nonzero. Straddles with an outside head before
the fifth and both-later geometries remain
separate. No general width bound changes.

## 1. The original degree-six primitive across both signed copies

Use \(y=1-c\), original reverse \(N=A^{\mathsf T}\),
\(v\) for the original ordinary vector,
\(d^\sharp=N(v y^2)-v y^3/3\), and \(D_t=d^\sharp_t/v_t\)
on true proper rows. The four initial proper
reflected rows are \(a,b,c,r\), the fifth \(s=1-c_{i_2}\),
and the sixth \(1-c_{i_1}\). Set
\[
 P_4(x)=\prod_{t=a,b,c,r}(x-t),\qquad
 q_5(x)=xP_4(x),\qquad q_6(x)=(x-s)q_5(x),\qquad z=1-\theta .
\]
Here \(z\) is nongrid. The actual paired support
has \(v|_\theta=\kappa\ell\) with \(\kappa\ne0\);
\(B_d=d^\sharp_p+d^\sharp_j\ne0\) by the nonzero
signed head pool and their equal nonzero \(w\).
The actual \(N\ell=\alpha\ell+d^\sharp R_4(y)\)
has \(R_4\) a nonzero multiple of \(P_4\), the
four proper roots strictly earlier than \(j\)
in reverse. This is the original signed advance,
not a tested shift. At the actual fifth
\[
       B=\frac{v_j N_{s,j}}{v_s}
                       =\kappa D_s R_4(s)\ne0
\]
by that same advance and \(D_s\ne0\).
There is only one physical \(\theta\) donor there,
since \(p<i_2\) forward.

Consider the genuine scalar comparison
\[
              N(vq_6)-v Iq_6=d^\sharp J_7(y)+\alpha_7\ell
\]
in \(M_7^0=\mathbb R\ell+d^\sharp P_4\);
\(I\) denotes integration from reflected zero.
The actual rooted order budget is \(6+6+2=14\)
against \(E_6\), and both terms vanish at the
literal terminal. At the two original raw receivers \(j,p\)
the sole fixed ordinary donor that could
contribute to \(N(vq_6)\) is the sixth proper
\(i_1\). The literal forward origin is later
than \(p\) in reverse, and all other fixed
ordinary labels are roots of \(q_6\).
At \(j\) the sixth donor is later in reverse
and has no tap. At \(p\) it is either also later
(for \(i_1<p\)), or its actual single tap is
zero by \(N_{p,i_1}=A_{i_1,p}=0\).
Every other extra head is ordinary-zero.
Thus the only contributing source entries at
the two actual comparisons are
\(\kappa q_6(z)\ell\); neither a raw source
shift nor a condition on a two-step tap is
needed. Summing the two raw comparisons
therefore gives \(J_7(z)=\kappa q_6(z)R_4(z)\),
using \(B_d\ne0\) and both cancellations.
Call the adjusted polynomial
\(J_7^0=J_7-\kappa q_6(z)R_4\).
It is degree at most four. On all five actual
proper rows \(D_t J_7^0(t)=-I q_6(t)\):
for the initial four the adjustment vanishes
by \(R_4(t)=0\), and \(q_6\) has no earlier
ordinary source there; at \(s\) the actual
ordinary donor contributes \(B q_6(z)\),
exactly canceled by the displayed \(B\).
No original ordinary source or tableau entry
has been externally reweighted.

Let \(h(x)\) be the degree-at-most-four
interpolant through the four marked values
\(-I q_6(t)/D_t\) and value zero at \(s\).
Let \(k(x)=I q_6(s)P_4(x)/P_4(s)\).
Since \(J_7^0(z)=0\), the remaining actual
condition is
\[
                    D_s h(z)= k(z).
\]
The original \(I q_6(s)\ne0\) is checked
at every fixed placement, and \(P_4(z)\ne0\)
because \(z\) is nongrid. Thus \(h(z)\ne0\)
and \(D_s=k(z)/h(z)\).
Any outside head after the fifth but before
\(p\) in reverse contributes no ordinary moment
here; no signed assumption on it is needed.

## 2. The two true fifth projections and the actual first extra contact

Let \(U=D_s\) and \(D=d^\sharp_j/v_j\).
Use \(T_t(U)\), \(t=a,b,c,r,s\), for the
five proper scalar moment solve without the
\(\theta\) input. Its right sides are
\[
  \bigl(s^2/2,\ s^3/3+U,\ s^4/4+U L_4(s),\
                s^5/5+U L_5(s),\ s^6/6+U L_6(s)\bigr).
\]
The actual pure \(M_6\) component is
\(\ell\)-free here since \(s\ne z\).
Put \(K_0=H\), let \(K_1,K_2\) be the other
two signed comparators, and define
\[
       W_m(U)=\sum_{t=a,b,c,r,s} D_t t^m T_t(U)
                          - U K_m(s),\qquad m=0,1,2,
\]
where \(D_t=U\) for \(t=s\). At \(s\) the
only extra signed donor is \(d^\sharp_j\),
with actual normalized tap \(B D\).
The true proper taps are \(T_t(U)-B\lambda_t(z)\)
where \(\lambda_t(x)=(x/t)\prod_{u\ne t}(x-u)/(t-u)\)
on these same five nodes, by the five
actual scalar moments. Thus
\[
 W_m(U)=B\left[\sum_{t=a,b,c,r,s}D_t t^m\lambda_t(z)-D z^m\right].
\]

Use \(S_1=\sum_{t=a,b,c,r}D_t/(tP_4'(t))\),
the degree-three coefficient of the
interpolant of \(D_t/t\) through the first
four. Denote that interpolant by \(U_0(x)\),
and put \(E(x)=xU_0(x)\).
The degree-four interpolant through all
five \(D_t/t\) samples is
\(U_0(x)+\chi(U)P_4(x)\), where
\(\chi(U)=[U/s-U_0(s)]/P_4(s)\).
The cardinal identity
\((t-z)\lambda_t(z)
=-q_6(z)/[t((x-s)P_4)'(t)]\)
gives, for
\[
 \mathcal R=W_1-s W_0,\qquad
 \mathcal S=W_2-s W_1,\qquad
 Q=\mathcal S-z\mathcal R,\qquad P=W_1-zW_0,
\]
the two exact fifth projections
\[
                    P=-B q_6(z)\chi(U),\qquad
                    Q=-B q_6(z)S_1 .
\]
For the second, the factor \(t-s\) cancels
from the cardinal at the first four nodes
and the \(t=s\) term is zero. In particular
\(\mathcal R,\mathcal S\) are affine in \(U\):
the quadratic self tap cancels on taking
each \(W_{m+1}-sW_m\).
The global pure opening families are already
excluded by the
[original propagation argument](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-clean-five-signed-nongrid-pure-propagation/README.md).
On all other opening residue choices
\(S_1\) is checked a unit, so \(S_1\ne0\)
in the genuine field. It follows that
\(Q\ne0\) and
\[
 S_1 P-\chi(U)Q=0,\qquad
          D-E(z)=q_5(z)S_1\mathcal R(U)/Q .
\]
The latter follows from \(m=0\), the
five-node interpolation of \(D_t/t\),
and the first projection; explicitly
\(P+(z-s)W_0=\mathcal R\).
The original \(B\ne0\), \(q_6(z)\ne0\)
and \(\ell_s=0\) have been used here,
not any assumed zero fifth diagonal.

At the first actual extra row \(j\), the
ungauged ingress pays the genuine eliminated
own-diagonal equation. In its notation write
\(M_0(x)=\sum D_t m_t(x)\),
\(M_1(x)=\sum(t-x)D_t m_t(x)\),
\(V_0(x)=\sum D_t g_t(x)\).
Here \(m_t,g_t,e_t\) are the fixed four-node
solves for primitive, comparator and evaluation
moments, as in that ingress; indeed \(E=\sum D_t e_t\).
Putting \(\sum(t-x)D_t e_t=-q_5(x)S_1\)
into that original equation yields
\[
 (D-E(z))(M_1(z)-D G(z))
        +q_5(z)S_1[D(H(z)-V_0(z))-M_0(z)]=0 .
\]
It holds even if the actual first extra cubic
\(D\) or its diagonal is zero.

## 3. Guarded univariate system and complete lift

Substitute \(U=k/h\) from §1. Write
\(\widehat W_m=h^2 W_m(k/h)\),
\(\widehat{\mathcal R}=h\mathcal R(k/h)\),
\(\widehat Q=hQ(k/h,z)\) and
\(\widehat\chi=h\chi(k/h)\);
these all are literal polynomials. Let
\[
 \begin{aligned}
 \mathcal D&=E\,\widehat Q+q_5 S_1\widehat{\mathcal R},\\
 F&= S_1(\widehat W_1-z\widehat W_0)-\widehat\chi\,\widehat Q,\\
 T&=\widehat{\mathcal R}(M_1\widehat Q-\mathcal D G)
      +\widehat Q(\mathcal D(H-V_0)-M_0\widehat Q).
 \end{aligned}
\]
Then the actual \(z\) zeros \(F,T\).
Indeed \(h(z),\widehat Q(z)\ne0\)
are the actual earned guards, and \(D=\mathcal D/\widehat Q\)
above. The second polynomial is obtained
from the genuine first-extra equation by
canceling the actual \(q_5(z)S_1\ne0\)
and clearing just \(\widehat Q^2\).
Neither unknown is assumed integral.

The **original** degree caps are \(9,16\).
In fact \(h,k\in P_4\), \(\widehat W_m\in P_8\),
\(\widehat{\mathcal R},\widehat\chi\in P_4\),
\(\widehat Q\in P_5\), \(E\in P_4\),
and \(\mathcal D\in P_9\).
Also \(M_0\in P_5,M_1\in P_6\),
\(H-V_0\in P_2,\ G\in P_3\),
by their original fixed moment solves.
This proves the bounds before reduction.
The padded \((9,16)\) Sylvester determinant
therefore vanishes on a genuine original
solution, even with an original degree drop.

At \(1237,202751,202987\) the fixed
opening units and exact nonfamily
projector include every algebraic
residue choice of genuine \(X,Y_*,Z\).
The replay also checks the fixed \(I q_6(s)\)
and \(S_1\) units in every relevant case.
Thus all original determinant coefficients
are integral without needing valuation bounds
on \(z,D,U,B\) or the actual \(h(z)\).
At every place and nonfamily root the
padded determinant is a unit. The observed
reduced degrees are \(9\) and \(13\) or \(14\);
using the proved larger second cap does not
drop a physical infinity alternative:
with a first polynomial of full degree nine,
its leading coefficient accounts for the extra
padding. Consequently a zero original determinant
could not have the checked nonzero residue.

Standard mode computes first-extra scalar
taps literally, builds fifth taps as polynomials
in the unknown \(U\), and uses direct padded
Sylvester determinants in irreducible finite
factor fields. Direct mode independently
interpolates \(D_t/t,D_t\) by Gaussian
elimination. It calculates \(E,M_0,M_1,V_0\)
from those interpolants and their exact
primitives, measures \(h\) by independent
Gaussian interpolation, and solves fifth
constant and slope taps separately.
It works in each full square-free product
ring, with unit-checked Euclidean padded
resultants and a division-safe row-combination
fallback. Both modes cover 720 distinct
ordered fifth placements and 2160 algebraic
contacts per prime, and byte-match the exact
norm products. No compiler or root sorting
was used.

## 4. An actual chronological consequence

In any surviving no-outside straddle
with the stated hypotheses, the eliminated
zero-tap branch forces \(A_{i_1,p}\ne0\).
Thus \(p<i_1\) by actual lower triangularity
and different clocks. Furthermore at least
four distinct original head labels precede
\(i_1\). Indeed \(wP_2(c)\subset F_6\),
and its actual \(A\) advance lies in true
\(F_7\) and is zero at the first ordinary
proper clean raw \(i_1\).
Every nonzero earlier \(w\) sample is the
unique actual head raw at its label, apart
from the \(\theta\) duplicate of which only
\(p\) is earlier; core masks and literal
origin give zero. If at most three distinct
heads were earlier, the three genuine
\(A(w c^k)_{i_1}=0\), \(k=0,1,2\), would
kill all their individual weighted head
taps by Vandermonde, including
\(A_{i_1,p}w_p\). Since \(w_p\ne0\),
this contradicts the just-earned tap.
This is a physical necessary lower cap
on the remaining early chronology, not a
proof against all of its four-head cases.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
