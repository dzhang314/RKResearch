# The two live heads before a dead third debut

Assume the real normalized width-twenty DIRK14 seven-pair chart of ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), with eight ordinary nonzero weights, a weighted literal first class, and one ordinarily weighted exterior singleton. Suppose the third proper retained debut has zero sixth head.

* In either physical placement of the second live raw, the ratio of the two previous live heads is determined by their proper clocks and the clock of the dead third raw. The true fourth-debut condition then reduces to a polynomial of degree at most four in its clock.
* If the second live raw is physical stage \(7\), its quadratic ghost tap rows are in the setting of the [late-ghost theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-late-ghost-norm/README.md). The first live ghost polynomial does not vanish at the second live clock, and the actual stage-\(7\) diagonal is zero. Only the degree-at-most-\(390\) \(S\) factor norm from that theorem is needed.

This is not an exclusion of the stage-\(7\) placement or of the terminal live stage-\(8\) placement. The unrestricted real stage bounds are unchanged.

## 1. An exact head ratio for either placement

The [dead-third restriction](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-second-tap/README.md) gives the actual ordinary-weighted dead row \(9\) at a nonzero proper clock \(r\), with zero diagonal, all five exterior ghosts before it, and the first two proper debut rows live. Work in units divided by \(r\). Denote the first two proper clocks by \(a,b\), the dead third clock by \(1\), and the trimmed width-eight tableau output by \(\boldsymbol\beta^{\mathsf T}\). Thus \(\boldsymbol\beta\) is the actual scaled row \(9\) with its zero last entry removed; its scalar quadrature is exact through degree six. On the five physical ghost axes \(\boldsymbol\beta^{\mathsf T}\) is a nonzero multiple of the original mask covector \(\alpha\). Let \(\mathbf h\) be the genuine \(F_6\) head of the normalized original tableau, with \(h_a,h_b\ne0\) and \(h_1=0\) at these three proper raws. There is no completed pair in their original prefixes.

Define
\begin{equation}
 \begin{split}
    G(x)&\coloneqq x(x-a)(x-b),\qquad
    J_s f\coloneqq\int_0^s f(x)\,dx,\qquad
    n_i\coloneqq J_1(x^iG)\quad(0\le i\le3),\\
    R(x)&\coloneqq
       \det\begin{bmatrix}n_0&n_1&n_2\\ n_1&n_2&n_3\\ 1&x&x^2\end{bmatrix},
    \qquad p(x)\coloneqq G(x)R(x).
 \end{split}
\tag{1}
\end{equation}
Then \(J_1 p=J_1(xp)=0\). The determinant \(R(1)\) is the two-by-two moment determinant of \((x-1)G\) on \(1,x\); it is nonzero by the [proper triple Gram norm](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-invariant-mask-early-live/README.md#3-a-forbidden-quadratic-place-for-every-root). That nonvanishing depends on the proper-node grid after the determinant has been formed, not on invariance of the current mask. In particular \(p\ne0\).

Take the vector equal to \(p(c_i)\) on the five actual ghost axes and zero at all non-ghost raws. Do not identify it with the untruncated vector \(p(\mathbf c)\), which can be nonzero at the dead third clock and at later nodes. Because \(p,xp\) vanish at the three non-ghost clocks \(0,a,b\) of the trimmed output, exact scalar integration gives zero pairing of the truncated vector with \(\alpha,\alpha C\). Both tests have degree at most six and the dead raw's own diagonal is zero. The vector is therefore in the true \(F_5=\ker(\alpha,\alpha C)\) on the ghosts.

At each of the two original live rows \(a,b\), the truncated vector and \(p(\mathbf c)\) have the same values throughout its actual causal prefix. Their \(A\)-outputs agree there. The first vector advances from \(F_5\) to \(F_6\), and the scalar primitive discrepancy of \(p(\mathbf c)\) is also in \(F_6\) since \(\deg p\le5\). The difference of the two advances, evaluated at \(a,b\), shows
\begin{equation}
                      h_a J_b p-h_b J_a p=0 .
\tag{2}
\end{equation}
Indeed the \(F_6\) restriction at those two raws is the head line, because \(F_6^0\) is supported on the ghosts. If both \(J_a p\) and \(J_b p\) were zero, the primitive of \(p\), of degree at most six, would have double roots at \(0,a,b\). It would be a multiple of \(G^2\); its value at \(1\) is zero but \(G(1)\ne0\), a contradiction to \(p\ne0\). Thus both evaluations are nonzero by (2) and liveness of both heads. In particular the ratio \(h_b/h_a=J_b p/J_a p\) involves only the three proper clocks.

An exact coefficient expansion also identifies
\begin{equation}
                         J_a p=-\frac{a^3(a-1)^2}{151200}\,F(a,b),
\tag{3}
\end{equation}
where \(F\) is the degree-five \(\texttt{adjoint}\) factor in the late-ghost theorem. The identity with \(a,b\) interchanged gives \(J_b p\). Thus \(F(a,b)\ne0\) under the present dead-third assumptions, without asserting nonvanishing on unrelated clock charts.

## 2. A fourth-debut polynomial of degree at most four

For this calculation choose the common scale of the head so \(h_a=J_a p,\ h_b=J_b p\). Let \(U_a=(b-x)/(b-a),\, U_b=(x-a)/(b-a)\) and define two primitives by
\begin{equation}
 \begin{split}
     V_a(x)&\coloneqq x^2(x-1)^2(x-b)^2,\qquad
     I_a(x)\coloneqq \frac{h_a V_a(x)}{V_a(a)}
                           \left[1-\frac{V_a'(a)}{V_a(a)}(x-a)\right],\\
     V_b(x)&\coloneqq x^2(x-1)^2(x-a)^2,\qquad
     I_b(x)\coloneqq \frac{h_b V_b(x)}{V_b(b)}
                           \left[1-\frac{V_b'(b)}{V_b(b)}(x-b)\right],\\
     q_a&\coloneqq I_a',\qquad q_b\coloneqq I_b'.
 \end{split}
\tag{4}
\end{equation}
The derivatives \(q_a,q_b\) vanish at all four old clocks \(0,a,b,1\), and their primitives vanish at \(0,1\). These two independent choices avoid dividing by any individual primitive moment. Let \(I_0\) be the polynomial divisible by \(x^2(x-1)^2(x-a)(x-b)\) with affine cofactor chosen so that \(I_0'(a)=-h_a,\ I_0'(b)=-h_b\), and write \(p_0\coloneqq I_0'\). The interpolating affine cofactor exists uniquely since the two clocks are distinct and the other factors at each simple root are nonzero. In particular \(I_0\) is zero at all four old clocks, \(p_0(0)=p_0(1)=0\), and all three derivative probes have degree at most six.

For either ordinary probe \(q_i\), strip its ghost entries from its actual input. The stripped vector is in \(U=F_6^0\), since \(\alpha\) applied to it is zero by the actual degree-six quadrature for \(q_i\) and the zeros at the old non-ghost clocks. Therefore the compensated primitive discrepancy belongs to \(F_7\). In the first three proper prefixes the remaining input is zero. The affine head multipliers of the two discrepancies are consequently \(-U_a,-U_b\), by the two live heads in (4). For the marked input \(p_0(\mathbf c)+\mathbf h\), again strip its ghost entries. They are in \(U\) because \(\boldsymbol\beta^{\mathsf T}p_0(\mathbf c)=J_1p_0=0\) and \(\boldsymbol\beta^{\mathsf T}\mathbf h=0\) by rooted order seven and \(\mathbf h\in F_6\). All old non-ghost values of this input are zero by the defining interpolation. Its discrepancy is again in \(F_7\), now with zero affine multiplier because \(I_0\) vanishes at both live heads.

Let \(t\) be the actual fourth distinct proper debut and \(\delta_t\) its actual diagonal. There is no pair completion strictly before it. Thus each of these three compensated inputs is zero throughout its strict prefix. Writing \(q,I,U_*\) for the two-component polynomial rows \((q_a,q_b),(I_a,I_b),(U_a,U_b)\), the columnwise equations at \(t\) are \(\delta_t q=I-h_t U_*\) and \(\delta_t(p_0+h_t)=I_0\). Use the two-by-two determinant of two rows, written \(\wedge\), to define
\begin{equation}
     D\coloneqq q\wedge U_*,\qquad
     X\coloneqq I\wedge U_*,\qquad
     N\coloneqq q\wedge I,\qquad
     {\mathcal R}\coloneqq X(p_0D+N)-I_0D^2 .
\tag{5}
\end{equation}
The equations give \(\delta_t D(t)=X(t)\), \(h_tD(t)=N(t)\), and \({\mathcal R}(t)=0\), including if \(D(t)=0\).

Here is the exact factor cancellation. Put \(W=x(x-1),\, V=(x-a)(x-b)\), and write \(q=WV f,\ I=W^2 g,\ I_0=W^2 V L\). Set \(D_0=f\wedge U_*,\,X_0=g\wedge U_*,\,N_0=f\wedge g\). After removing the factor \(W^3V\) from \(\mathcal R\), the bracket is
\begin{equation}
                 X_0(p_0D_0+W^2N_0)-WV^2 L D_0^2 .
\tag{6}
\end{equation}
At each of \(s=a,b\), the first two factors of the first term both vanish: \(I(s)=h_s U_*(s)\) and \(p_0(s)=-h_s\). Thus \(V^2\) divides (6). At either \(s=0,1\), the bracket is divisible by \(W\) from \(p_0=(W^2 V L)'\). From \(I'=q\) one has \(2W'(s)g(s)=V(s)f(s)\). After dividing (6) by \(W\), this identity cancels its evaluation at \(s\), so \(W^2\) divides the bracket. Altogether \(\mathcal R\) is divisible by \(W^5 V^3\). Its degree is at most \(20\): \(\deg N\le12\) since \(q=I'\) cancels the degree-\(13\) term; at degree \(21\) in (5) the top terms of \(X p_0D\) and \(I_0D^2\) agree since \([x^7]D=7[x^8]X\) and \([x^6]p_0=7[x^7]I_0\).

Hence \(\mathcal R/(W^5V^3)\) is the stated degree-at-most-four polynomial. At the genuine fourth proper debut the four old-clock factors are nonzero by definition. At an old clock, or at a triple where the reduced polynomial is identically zero, this calculation makes no exclusion. In particular it does not supply a uniform nonvanishing claim or exclude the \(b=\text{stage }8\) placement.

## 3. Excluding the stage-\(7\) zero pivot

Now assume the second live raw is physical stage \(7\), with late ghost clock \(d\) at stage \(8\), and suppose \(Q_a(b)=0\) in the late-ghost theorem. Retain its notations \(Q_a=(x-d)(u_a+v_ax)\) and the sextic \(H(a,b)\); \(H(a,b)=0\) is that theorem's zero-pivot determinant. Set
\begin{equation}
 \begin{split}
  h&\coloneqq 210G(1)^2,\qquad d_*\coloneqq h-210J_1(G^2),\\
  E(a,b)&\coloneqq (1-b)h-210J_1(G^2),\\
  m_i^*&\coloneqq h n_{i+1}-d_* n_i\quad(0\le i\le2),\\
  T(a,b)&\coloneqq-\frac{3600}{a^3}
      \left[(m_2^*-b m_1^*)J_a G+(b m_0^*-m_1^*)J_a(xG)\right].
 \end{split}
\tag{7}
\end{equation}
The denominator \(a^3\) divides the polynomial numerator and \(a\ne0\). The late-ghost formula gives \(d=d_*/h\). If \(d=b\), then \(E=0\). If \(d\ne b\), \(u_a+v_a b=0\), and (7) is this affine evaluation from the adjugate of the invertible moment matrix, multiplied by the known factors. Thus \(T=0\), with no division by \(Q_a(b)\).

The two exact resultants in \(b\) are
\begin{equation}
  \operatorname{Res}_b(H,E)=-210(a-1)^2 C_1(a),\qquad
  \operatorname{Res}_b(H,T)=175 a^4(35a^3-60a^2+30a-4)^2 C_2(a).
\tag{8}
\end{equation}
Both degree-fourteen integer polynomials \(C_1,C_2\) are specified by their coefficients in [the exact replay](replay.py). By the [proper-pair Gram theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-tail/README.md#2-the-ratio-cannot-be-a-root-in-the-actual-chart), the displayed cubic at \(a\) is nonzero on this actual \(a,r\) pair. Also \(a\ne0,1\). Hence \(a\) is a root of \(C_1\) if \(d=b\), and of \(C_2\) otherwise. The irreducibility checks preserve the characteristic-zero degree. For \(C_1\), the possible proper factor degrees modulo \(17\) are \(1,13\), and modulo \(31\) are \(6,8\); the disjoint subsets rule out any rational factor by Gauss's lemma. For \(C_2\), the mod-\(31\) reduction is irreducible.

Work at a place above \(19\). In the equal-clock branch \(C_1\) has a simple root \(u\) in the quadratic residue field with \(u^2+9u+15=0\). In the distinct branch \(C_2\) has a simple root \(11\) in the prime field. Hensel's lemma lifts the first root to the unramified quadratic extension of \(\mathbb Q_{19}\) and the second to \(\mathbb Q_{19}\). Irreducibility identifies the field generated by the actual \(a\) with the field generated by the corresponding lift over \(\mathbb Q\), and so gives the actual \(a\) a place with the stated residue. This does not assert a real or order-preserving conjugation. Extend the valuation to the field of the actual tableau, parameter, and other clocks. If necessary use a transcendence basis followed by algebraic extension.

At this extended place the leading coefficient in \(b\) of \(H(a,b)\) is a unit in both residues; its degree is two. Therefore the actual \(b\) is also integral, by \(H(a,b)=0\) (if \(b\) were nonintegral, its leading term would be strictly smallest in valuation). Each reduced gcd of \(H\) and the applicable \(E,T\) is linear. It sets \(\bar b=15u+12\) when \(\bar a=u\), and \(\bar b=8\) when \(\bar a=11\). All these residues are nonzero and \(\bar a,\bar b,1\) are distinct.

Now the [projective prime-field theorem at nineteen](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-nineteen-complete/README.md) excludes a nonintegral \(\theta\) at this chosen place, by its projective infinity case. Hence \(\theta\) is integral and all proper original roots of \(W_\theta=J_7+\theta J_6\) are integral, since its leading coefficient \(6435\) is a unit and it can be made monic. In particular the actual original dead clock \(r\) is integral. Before specialization \(r,ar,br\) are three original roots of this same hull, so the two parameter-free equations
\begin{equation}
 \begin{split}
                J_7(ar)J_6(r)-J_7(r)J_6(ar)&=0,\\
                J_7(br)J_6(r)-J_7(r)J_6(br)&=0
 \end{split}
\tag{9}
\end{equation}
hold without dividing by a Jacobi value. The two reduced polynomial gcds in \(r\), for the two respective branches, are exactly \(r\). Thus \(\bar r=0\). But \(W_\theta(r)=0\) then forces \(\bar\theta=-J_7(0)/J_6(0)=8/7=12\) in the prime field: \(J_6(0)=7\) is a unit and \(J_7(0)=-8\). This is precisely the covered near-zero projective residue, a contradiction. In particular the proof does not presume that the unknown original parameter has degree at most two.

## 4. Consequence for the remaining stage-\(7\) branch

The preceding step proves \(Q_a(b)\ne0\). The exact stage-\(7\) residual factorization in the late-ghost theorem now applies. Its degree-five factor \(F\) is nonzero by (3), so the actual stage-\(7\) diagonal is zero, and \(S(a,b)=0\). Its only later retained receiver, ghost \(8\), has a nonzero physical tap into it: the genuine first adjoint column gives \(\beta_8 A_{87}=\beta_7(1-b)\), with all the factors on the right and \(\beta_8\) nonzero. No other receiver equation is imposed here.

The \(S\)-only norm is exactly the degree-seven homogeneous ordered-triple factor from the earlier proof. Its role degrees \((4,3,6)\) give degree at most \(390\) in the parameter. It is nonzero since its exact product at the earlier square-free splitting witness \(\theta=0\) modulo \(19\) is \(8\), with no zero, repeated, or omitted-clock role. The earlier larger historical norm is unchanged. No matching of its remaining roots to the fourth/fifth equations is claimed.

## Replay

The standard and direct modes check the head coefficient identity, the exact fourth polynomial degree and multiplicities, the two resultants and irreducibility patterns, and both simple local residues with their exact gcds. They do not rerun the inherited projective screen.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
