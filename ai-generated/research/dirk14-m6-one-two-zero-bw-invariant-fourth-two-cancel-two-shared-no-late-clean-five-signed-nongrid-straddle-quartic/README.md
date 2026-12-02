# Real DIRK14 M6 (1,2): an exact no-outside quartic for the signed nongrid straddle

In the original real width-19 order-14 DIRK
[ungauged signed nongrid chart](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-clean-five-signed-nongrid-raw-ingress/README.md),
retain full \(E_{11}\), the M6 gain and \((k,z_{\rm rank})=(1,2)\),
\(F_4=U_f\), zero numerical \(bw\) pools, the two formal cancellations,
two original mismatched shared heads and the distinct reverse clock.
The genuine no-late conclusion and clean-five tail \(i_3=15\) are
imposed, but no raw lower-support guard is used. The true
nongrid class has ordinary weights of opposite nonzero sign at
\(p<j\). Assume \(p<i_2<j<i_3\) with no outside head between \(j\)
and the fifth proper \(i_2\) in reverse. No restriction is placed on
heads that are later than the fifth in reverse, nor on the actual
first forward proper tap \(A_{i_1,p}\).

For every allowed fixed initial proper opening and fixed fifth proper
clock, at most **four** normalized fifth cubic values are possible.
For each, the nongrid clock and the first extra and fifth normalized
tap rows are uniquely determined (among taps from the four/five
proper receivers and the actual \(\theta\) row). The compatible
quartic may have real roots; this is not an existence certificate
or a width-19 exclusion. It makes no assertion about a later row
or an unused terminal-to-donor tap.

## 1. Actual rows and the exact quartic

In reflected clock \(y=1-c\), write \(N=A^{\mathsf T}\),
retain the actual ordinary vector \(v=b\) and
\(d^\sharp=N(vy^2)-vy^3/3\).
Let \(a,b,c,r\) be the first four proper clocks, \(s=1-c_{i_2}\)
the fifth, \(z=1-\theta\), \(P_4(x)=\prod_{t=a,b,c,r}(x-t)\),
\(q_5=xP_4\), \(q_6=(x-s)q_5\). In formulas with these four
clock names, \(b\) is a clock, not an ordinary coefficient.
Write \(D_t=d^\sharp_t/v_t\) on the proper rows, \(U=D_s\), and
\(D=d^\sharp_j/v_j\). All prescribed proper clocks and their
differences are units at the checked places. The pure initial power
families are independently excluded by
[actual propagation](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-clean-five-signed-nongrid-pure-propagation/README.md).
The nonfamily initial opening has the verified degree-six monic
complement and exactly guarded opening reconstructions from the
[signed pair](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-clean-five-signed-nongrid-both-later-pair/README.md)
and its pinned ingress; only the initial algebraic field is used
here, not the pair's both-later chronological conclusion.

Use actual calibrated \(K_0=H,K_1,K_2,L_4,L_5,L_6\). Write
\(m_t,g_t,e_t\) for the four-node moment solves on \(k=1,2,3,4\)
with right sides respectively \(x^{k+1}/(k+1)\),
\((0,1,L_4,L_5)\), and \(x^k\).
Define
\[
 \begin{split}
 M_0&=\sum_tD_tm_t,\quad M_1=\sum_t(t-x)D_tm_t,\quad
 V_0=\sum_tD_tg_t,\quad E=\sum_tD_te_t=xU_0,\\
 H_0&=H-V_0,\qquad A_2=K_1-\sum_t tD_tg_t,\qquad
 G=A_2-xH_0 .
 \end{split}
\]
Here \(U_0\) is the cubic interpolant of \(D_t/t\) on the
four proper rows, with cubic coefficient \(S_1\).
Thus \(H_0,A_2\) have degree at most two.

At the true first extra raw row \(j\), the actual own ordinary
diagonal \(\delta_j=A_{jj}\) is subtracted in the scalar moments,
so its normalized proper taps are \(m_t(z)+Dg_t(z)-\delta_je_t(z)\).
The exact signed first two comparisons in the ingress give
\[
 (D-E(z))(M_1(z)-DG(z))
                  +q_5(z)S_1[D H_0(z)-M_0(z)]=0,\qquad
 -\delta_j q_5(z)S_1=M_1(z)-DG(z).
\]
No condition on the individual value \(D\) or the own diagonal is
needed. The actual fourth-order polynomial \(R_4\) in the signed
advance \(N\ell=\alpha\ell+d^\sharp R_4(y)\) is a nonzero multiple
of \(P_4\) with four earlier proper roots. At the fifth, there is
exactly one \(\theta\) donor \(j\), so the actual normalized ordinary
tap \(B=v_j N_{s,j}/v_s=\kappa U R_4(s)\) is nonzero.

Let \(T_t(U)\) be the five-proper scalar solve on \(k=1,\ldots,5\)
with right sides
\((s^2/2,s^3/3+U,s^4/4+UL_4(s),s^5/5+UL_5(s),s^6/6+UL_6(s))\),
without the \(\theta\) donor. In the genuine row the corresponding
normalized proper taps are \(T_t(U)-B\lambda_t(z)\), where
\(\lambda_t(z)=(z/t)\prod_{u\ne t}(z-u)/(t-u)\) on these five nodes.
This preserves all five actual moments; the fifth's comparator
\(\ell_s\) is zero. Put
\[
 W_m(U)=\sum_{t=a,b,c,r,s}D_t t^mT_t(U)-U K_m(s),\quad
 \mathcal R=W_1-sW_0,\quad \mathcal S=W_2-sW_1,\quad
 \chi(U)=\frac{U/s-U_0(s)}{P_4(s)} .
\]
The \(W_m\) are quadratic, and \(\mathcal R,\mathcal S\) affine
because the self terms cancel exactly. Subtract \(z\) times the
zero-marked signed fifth read from the one-marked read, and
subtract \(z\mathcal R\) from \(\mathcal S\). The two combinations
kill the actual signed tap \(BD\), and the second one also kills
the \(t=s\) summand. The leading coefficients of the four- and
five-point interpolants of \(D_t/t\) give
\[
 \begin{gathered}
 W_1-zW_0=-Bq_6(z)\chi,\qquad
 Q:=\mathcal S-z\mathcal R=-Bq_6(z)S_1,\\
 F:=S_1(W_1-zW_0)-\chi Q=0,\qquad
 D-E(z)=q_5(z)S_1\mathcal R/Q .
 \end{gathered}
\]
For the last identity, the zero-marked read is
\(W_0=B[E(z)+z\chi P_4(z)-D]\), and
\(W_1-zW_0+(z-s)W_0=\mathcal R\).
The guards \(q_6(z)\ne0\), \(B\ne0\) and the checked \(S_1\ne0\)
earn \(Q\ne0\), independently of whether \(A_{i_1,p}=0\).

Here an ordinary exact division gives a stronger low-degree
projection than padding the preceding first-row eliminant.
Define polynomials
\[
 B_0=\frac{E H_0-M_0}{q_5},\qquad
 B_2=\frac{M_1+xM_0-E A_2}{q_5}.
\]
At each of the four actual proper contacts \(t\), the true proper
tap vector is \(m_u(t)+D_tg_u(t)\), including its actual own
tap, since the true scalar moments determine all four and
causality gives zeros on all later ones. No nongrid ordinary or
signed contribution is earlier. The measured zero- and one-marked
signed comparisons are \(D_tH(t)\) and \(D_tK_1(t)\).
Since \(E(t)=D_t\), these make both numerators vanish at \(t\).
Both numerators also vanish at zero by \(E(0)=M_0(0)=M_1(0)=0\).
These five genuine roots justify exact division by the monic
\(q_5\), with no assumption about the unknown \(z\).
The numerators have degree at most six, since
\(M_1+xM_0=\sum tD_tm_t\) has degree at most five. In particular
\[
 [x]B_0=S_1[x^2]H_0,\qquad [x]B_2=-S_1[x^2]A_2 .
\]
Use the expression for \(D-E\) in the original first-extra
equation. Cancel the actual nonzero \(q_5(z)S_1\), then substitute
the two exact polynomial divisions. As
\(M_1-EG=q_5(B_2+xB_0)\) and \(Q+z\mathcal R=\mathcal S\),
the original equation becomes
\[
 L:=Q[\mathcal S B_0(z)+\mathcal R B_2(z)]
       +S_1\mathcal R[\mathcal S H_0(z)-\mathcal R A_2(z)]=0 .
\]
Its apparent \(z^2\) coefficient cancels identically by the last
coefficient formulas. Thus \(F=a(U)+zb(U)\) and \(L=c(U)+zd(U)\)
are affine in \(z\), with each coefficient of degree at most two
in \(U\). The necessary projector
\(\Pi(U)=b(U)c(U)-a(U)d(U)\) has exact cap four.

## 2. Complete finite unit and degree guards

At each of 202751 and 202987 the six fixed proper labels split
simply, the 360 ordered initial placements have 1,080 nonfamily
root contacts after their exact opening factorization and
reconstructions, and either remaining proper label can be \(s\).
The standard calculation uses FLINT factor fields and direct
tap-moment/cardinal sums; the independent direct calculation uses
stdlib quotient product rings, Gaussian interpolation and
polynomial primitives. At a nonunit Euclidean pivot it splits the
squarefree product ring into the two coprime factors and combines
the determinant residues by exact CRT. Both independently check
the two divisions and affine leading cancellation, and reproduce
all seven norm products on all 2,160 algebraic placements.

Over the characteristic-zero opening field all coefficients
computed here are integral at any extension of each checked
place, by the pinned guarded opening reconstruction and nonzero
fixed cardinal denominators. The nonzero norms verify respectively:
\(S_1\), padded resultant of \(a,b\), \([U^4]\Pi\), \(\Pi(0)\),
and the padded resultants of \(\Pi\) with each of
\[
 b,\qquad \widehat Q=b\mathcal S+a\mathcal R,\qquad
 q_6^{\,h}=(-a)\prod_{t=a,b,c,r,s}(-a-tb)
\]
are units at all relevant embeddings. The first resultant has
padding \(2,2\); the last three have padding \(4,2\), \(4,3\),
\(4,12\). The first polynomial has full degree with unit leading
coefficient in every check. If a second polynomial drops degree,
the padded determinant includes only the corresponding *unit*
leading power of the first; no root at infinity is omitted.
No integrality assumption is made about an unknown real solution
before this step.

An actual \(U\) is a root of the monic rescaling of \(\Pi\), hence
algebraic and integral at all these places, and is a unit since
\(\Pi(0)\) is a unit. The nonzero determinant for \(a,b\) gives
\(b(U)\ne0\) from the original \(F=0\), and the later determinants
make \(b(U),\widehat Q(U),q_6^{\,h}(U)\) units. Thus
\(z=-a(U)/b(U)\) is unique, with \(z\) and every \(z-t\) for
\(t=a,b,c,r,s\) units at these places. The actual \(Q,B\) are
units and the formula in §1 fixes \(D\) integrally. Finally
\(\delta_j\) is determined integrally by
\(-\delta_jq_5(z)S_1=M_1(z)-DG(z)\), and the actual normalized
proper taps at \(j\) and \(s\), including the latter's own
diagonal, are determined by the stated moment solves. Nothing
here normalizes either raw signed weight to a unit or forces a
raw coupling to be zero.

This gives four possible actual *normalized* data choices per fixed
opening, not 2,160 real tableaux and not a lower-bound change.
The live-tap/no-outside case still needs a genuinely independent
earlier physical or reverse contact to exclude those choices.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
