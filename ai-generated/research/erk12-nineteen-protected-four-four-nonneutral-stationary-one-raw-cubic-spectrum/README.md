# Finite first-clock spectrum when only one later-root raw has arrived

**Theorem.** In the [four-raw normal form](../erk12-nineteen-protected-four-four-nonneutral-stationary-four-raw-bank/README.md), suppose precisely one of the two unscored \(a\)-raws precedes the earlier positive fixed failure at \(e\). Write \(t=c_3\). The spare raw clock is \(\sigma=2t\). For each of the twenty ordered choices \(e,a\), \(t\) is either \(a\), a root of an explicit cubic, or a root of an explicit squarefree polynomial of degree eleven. These three sets are disjoint. In all, their necessary real spectrum consists of **250 ordered triples \((e,a,t)\)**, not tableaux, early prefixes, or even feasible clocks. If \(t\ne a\), physical 4 is the spare raw, physical 5 is canonical, and the first \(a\)-raw cannot have amplitude \(P(a)\). In fact that amplitude is impossible also when \(t=a\).

All variables used below are from the real original pair representative. Stages 1–7 and both fixed receivers are strictly before 18, so no reduced tableau or new order assumption is used. Scale the forward cubic \(P\) to be monic in scalar polynomials when forming the fixed arithmetic; the equations are homogeneous under a common change of the genuine amplitude scale.

## The only exceptional early clock

The [four-site census](../erk12-nineteen-protected-four-four-nonneutral-stationary-four-raw-bank/README.md) gives \(c_4=c_5=2t\). This cannot equal \(a\), because then both \(a\)-raws would precede the earlier failure. Therefore \(2t=\sigma\), with one raw and one canonical at stages 4 and 5. If \(t=a\) the clock is already determined; otherwise 3 is canonical: its amplitude is nonzero, its clock is neither \(a\) nor \(\sigma\), and it is not dirty or a positive fixed failure. Thus \(w_3=P(t)\ne0\). Stages 6 and 7 have normalized clocks different from \(0,1,2\) by the [harmonic inlet](../erk12-nineteen-protected-four-head-harmonic-honest-cut/README.md). They cannot share a clock: a repeat at \(a\) would use both \(a\)-raws, and at any other clock both would be canonical. Any \(a\)-site among them must be the unique early \(a\)-raw \(r\). Hence they are either both canonical, or exactly one is \(r\).

For the rest of the derivation take \(t\ne a\) and set
\[
 x=c/t,\quad V=w/P(t),\quad A_0=A/t,\quad W=A_0((x-1)V),\quad
 H(s)=P(ts)/P(t)-s^2(2-s),\qquad R=P(2t)/P(t).
\]
Here multiples and \(W\) are stage columns. The true discrete harmonic formulas give \(V=s^2(2-s)\) and
\[
    W/V=g(s)\coloneqq (s-1)(3s-7)/[3(2-s)]
\]
at 3,6,7 (with \(s=1\) at 3); their validity at two *distinct* sixth/seventh clocks, canonical or not, was checked in the [actual seventh-row proof](../erk12-nineteen-nonneutral-four-three-seventh-row/README.md). At **both** rows 4,5 with \(x=2\) one has \(W=-(4+V)/3\), with \(V_4=-4\) and \(V_5\ne-4\).

Since \(W\) is a true fifth-grade pure, \(F_5=\langle d,u_*\rangle+w\mathcal P_2(C)\) supplies a single quadratic \(q\) such that \(U_W=W-Vq(x)\) is a linear combination of \(d,u_*\). At any canonical site \(U_W=0\), and \(q(1)=0\). The canonical site at 4 or 5 has amplitude \(R\ne0\), giving
\[
                q(2)=-(4+R)/(3R).
\]
At the other site \(k\), the unique spare raw, with amplitude \(V_k\ne R\), consequently
\[
        \frac{(U_W)_k}{P(2t)-w_k}=-\frac4{3P(2t)} .
\]
This computation holds **whichever of rows 4 and 5 is raw**. In particular \(U_W\) has nonzero \(u_*\)-coefficient. The earlier honest row annihilates \(A d=w\) and \(Au_*\), so it kills \(A U_W\). Use the two first-raw moment equations proved in the four-raw bank, with \(I_m=\int_0^e x^mP(x)\,dx\) and \(s_a=a/t\). Eliminating the two nonzero direct taps gives, without dividing by \(P(a)-w_r\) or by \(I_2-2t I_1\),
\[
 3 P(2t)(U_W)_r\,2t(I_2-2t I_1)
                +4a(P(a)-w_r)(I_2-aI_1)=0.                  \tag{1}
\]
For example, with \(Z_j=P(c_j)-w_j\), \(I_2-aI_1=A_{j_0k}Z_k\,2t(2t-a)\), \(I_2-2tI_1=A_{j_0r}Z_r a(a-2t)\), and \(A_{j_0r}(U_W)_r=-A_{j_0k}(U_W)_k\).

## The cubic if 6 and 7 are both canonical

Let \(S,Z\) be their distinct normalized clocks. The cubic \(H\) vanishes at \(1,S,Z\), and \(H(2)=R\ne0\). At the same three sites \(q=g\). The two degree-at-most-three polynomials must therefore satisfy
\[
 3(2-s)q(s)-(s-1)(3s-7)=H(s)/H(2):
\]
both sides vanish at the three sites and equal one at 2. Differentiating at 2 and substituting the known \(q(2)\) gives
\[
                  2t P'(2t)+2P(2t)=0 .                     \tag{2}
\]
No stage beyond 7 or unknown earlier \(a\)-raw amplitude was used here.

## The degree-eleven eliminant if one of 6,7 is the \(a\)-raw

Let \(S\) denote the *other*, canonical normalized clock. Then \(H(S)=0\), \(S\notin\{0,1,2,s_a\}\). The values \(q(1)=0,\ q(2)=q_2,\ q(S)=g(S)\) uniquely give
\[
 q(x)=(x-1)\{q_2+v(x-2)\},\qquad
 v=-\frac{3S-7}{3(S-2)^2}-\frac{q_2}{S-2}.
\]
At the early raw, \(w_r=P(t)s_a^2(2-s_a)\) and
\((U_W)_r=s_a^2(2-s_a)[g(s_a)-q(s_a)]\). Substitute these values into (1). The following polynomial presentation fixes the eliminant, including all clearings. Write \(P(X)=p_0+p_1X+p_2X^2+p_3X^3\). As polynomials in \(t\) put
\[
 \begin{gathered}
 P_t=P(t),\quad P_2=P(2t),\quad L_1=2P_2-4P_t,\quad L_0=8P_t-5P_2,\\
 B_0=2a^2(a-t)(I_2-2tI_1),\\
 G=B_0 t(L_1a+L_0t)+4ta(I_2-aI_1)[t^3P(a)-P_t a^2(2t-a)] .
 \end{gathered}
\]
The necessary common root \(S\) satisfies the following two quadratics:
\[
 \begin{split}
 f(S)&=-p_0+(-p_0-p_1t)S+(p_3t^3+P_t)S^2,\\
 g_0(S)&=G(S-2)^2-B_0(a-2t)^2(L_1S+L_0).
 \end{split}                                                \tag{3}
\]
They are equal to zero. The first is \(P_t H(S)/(S-1)\). For the second, before substitution of \(s_a=a/t\) one has
\[
 3P_2 (U_W)_r(S-2)^2
   =s_a^2(s_a-1)\{(L_1s_a+L_0)(S-2)^2-(s_a-2)^2(L_1S+L_0)\}.
\]
Multiplication of (1) by \(t^4(S-2)^2\) gives exactly \(g_0=0\). All divisions by \(S-1,S-2,t,P_t,P_2\) have been justified. A common finite root makes the fixed-size two-quadratic Sylvester determinant zero even if leading degree drops.

Its exact degree in \(t\) is 18 at every fixed orientation. To saturate the determinant in the replay, it is safe to discard factors supported on \(t(t-a)(2t-a)P_tP_2\): none can vanish here. One must **not** simply assume \(P_2+4P_t\ne0\): that would silently exclude the possibility that stage 4 is canonical. The replay first computes the determinant **without this extra guard** and explicitly checks its greatest common divisor with \(P_2+4P_t\) after removing only the justified guards. There is none. Thus removing that factor is not needed and does not hide any physical solution. The remaining eliminant is squarefree of degree eleven over the exact common splitting field. Its roots may include spurious values from elimination, repeated \(S\), or failing tree conditions.

The cubic \(P(2t)+4P(t)\) for a canonical stage 4 is coprime both to the eliminant and to (2) at all twenty ordered choices. Thus when \(t\ne a\) stage 4 is raw and stage 5 canonical in either case. Equations (2) and (3) and the possibility \(t=a\) exhaust the claimed finite projection. The checker also certifies that \(I_2/(2I_1)\) is in none of the three sets. The four-raw bank would force \(t=I_2/(2I_1)\) if the sole earlier \(a\)-raw had amplitude \(P(a)\); this excludes that subcase for every orientation, including \(t=a\).

## Real counts and the remaining scope

Use the five positive fixed roots in increasing order for row label \(e\) and column label \(a\). The entries are the numbers of distinct **real** roots of the degree-eleven eliminant:

| \(e\backslash a\) | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | – | 9 | 9 | 9 | 9 |
| 2 | 11 | – | 9 | 9 | 7 |
| 3 | 9 | 9 | – | 9 | 7 |
| 4 | 9 | 9 | 9 | – | 5 |
| 5 | 7 | 9 | 9 | 7 | – |

These sum to 170. The cubic has three distinct real roots per orientation, and the additional \(a\) contributes one; all sets are pairwise disjoint. This gives \(170+20(3+1)=250\). Sturm computations use exact polynomial remainders in the degree-eight field and certified real signs in one fixed ordered embedding, not floating-point roots. Only a first abscissa is finite here. No entire tableau, extension, or unconditional ERK12 stage improvement is claimed. The chronology with **both** \(a\)-raws before \(j_0\) remains separate.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
