# Five proper dirty debuts cannot end in a dead head on the clean-origin or no-clean mesh

**Scoped theorem.** Use a real marked width-20 order-14 \(C(2)\) chart with the actual grade-six refund by literal ghost axes and the outside pure bands \(F_6=K+\mathbf w\mathcal P_1(\mathbf c)\), \(F_7=K+\mathbf w\mathcal P_2(\mathbf c)\). Suppose the first five proper dirty rows have distinct nonzero clocks, their first four heads are nonzero, and the only earlier unmasked row besides them is the literal origin. It may be the sole clean or have dirty head zero as on the no-clean mesh. If the head satisfies either \(\mathbf w R=D(\mathbf c)\) on dirties with \(\deg R\le1\), or \(\mathbf w R=\mathbf c\odot D(\mathbf c)\) with \(\deg R\le2\), where \(D=L_7'/56\), then the fifth head is nonzero. This does not include an interposed additional dirty numeric zero or an extra repeated dirty copy before the fifth proper debut.

The actual bands and head relations in this scope are furnished, for example, by the [sole-clean-origin fourth-head packet](../dirk14-width-twenty-marked-c2-fourteen-live-origin-clean-fourth-head/README.md) or the [fifteen-singleton no-clean mesh](../dirk14-width-twenty-marked-c2-fifteen-live-mesh/README.md). We do not assume either the fourth or fifth diagonal is zero.

## 1. The first four and the dead fifth would force ordinary \(t\,dt\) moments

Suppose the fifth head is zero. Its clock \(r\ne0\) is a proper fixed root of \(D\), so \(0<r<1\). Dilate by \(r\), writing \(t_i=c_i/r\) for the first four proper clocks; the proposed dead fifth is at one. Divide each physical row read by \(r\) under this dilation. Let \(\Delta\) be the scaled fifth diagonal.

For \(f\in x\mathcal P_5\), add an affine multiple of the true head to cancel the first three proper inputs whenever their values \(f/w\) are affine, and use the full grade-six mask refund. Thus the physical inputs vanish at the literal origin and through the third proper row. At the fourth the only remaining \(A\)-read is its own scaled diagonal times its compensated value. With the true quadratic primitive law this gives exactly the first-four divided-difference identity
\[
       \operatorname{DD}_4((Jf-\delta f)/w)
                   =b\,\operatorname{DD}_3(f/w)
\]
for some \(b\), where \(\delta\) is the scaled fourth diagonal, \(\operatorname{DD}_4\) means third divided difference on the first four, and \(\operatorname{DD}_3\) means second on the first three. This is the same identity as in the [explicit-fifth calculation](../dirk14-width-twenty-marked-c2-fourteen-live-one-proper-clean-complete/README.md#1-an-explicit-fifth-forces-the-resonance-directly), but the fifth here is dead, not necessarily explicit.

At the fifth the pure seventh part vanishes. In the same first-three-zero comparison, the only remaining inputs are its own scalar input \(f(1)\) (the head is zero) and the first-four third divided difference times a fixed factor from its fourth tap. Thus \(Jf(1)-\Delta f(1)\) is, on all \(x\mathcal P_5\), a linear combination of the first-four third and first-three second divided differences of \(f/w\). No other retained physical tap is possible by the stated chronology.

Let
\begin{equation}
 V(t)\coloneqq\prod_{i=1}^{4}(t-t_i),\qquad
 M_k\coloneqq\sum_{i=1}^4\frac{t_i^k}{w_iV'(t_i)} .
\end{equation}
These barycentric weights are nonzero. The first-three coefficients differ from the first-four coefficients by \(t_i-t_4\). Test the two linear identities on \(x^k\) with \(1\le k\le6\), and write \(K_0=k+1\). They give
\begin{equation}
 \begin{aligned}
 (1-K_0 b)M_{k+1}&=K_0 a M_k,\qquad &&a=\delta-bt_4,\\
 1/K_0-\Delta&=C_0 M_k+\xi M_{k+1}
 \end{aligned}
\end{equation}
for real constants \(C_0,\xi\). The literal fifth diagonal term has been retained.

Put \(D_u=1-bu\) and \(\Xi_u=C_0+u(\xi a-C_0b)\). Multiplying the second identity by \(K_0D_{K_0}\) and using the first yields
\[
           (1-\Delta K_0)D_{K_0}=K_0\Xi_{K_0}M_k .
\]
Compare adjacent \(k\) using the recurrence for \(M_{k+1}\). For each \(K_0=2,\ldots,6\) this gives
\[
 D_{K_0}\left\{
 (1-\Delta(K_0+1))D_{K_0+1}\Xi_{K_0}
       -(K_0+1)a(1-\Delta K_0)\Xi_{K_0+1}\right\}=0.
\]
At most one of the five factors \(D_{K_0}\) vanishes, so the cubic in braces is identically zero as a polynomial in \(K_0\). At \(K_0=-1\) it says \(\Xi_{-1}=0\). Therefore \(\Xi_u=C_0(u+1)\) with \(C_0\ne0\): if \(C_0=0\), \((1-\Delta u)D_u\) would vanish at six distinct points despite having constant term one. Cancelling \(C_0(K_0+1)\) gives the polynomial identity
\[
 (1-\Delta(K_0+1))(1-b(K_0+1))
                 =a(1-\Delta K_0)(K_0+2).
\]
If \(\Delta\ne0\), its quadratic coefficients give \(b=-a\), and its linear coefficients then give \(\Delta=0\), a contradiction. Thus the fifth is actually explicit. The remaining coefficients give \(a=1,b=-1\).

It follows that \((k+2)M_{k+1}=(k+1)M_k\) for \(1\le k\le6\). Here \(M_1\ne0\) by the four distinct nonzero nodes. Thus the normalized four-node functional with weights \(t_i/(w_i V'(t_i))\) has moments \(2/(j+2)\) through degree six, precisely those of the positive probability density \(2t\,dt\) on \([0,1]\).

## 2. The fixed Lobatto numerator gives the contradiction

Apply this actual weight functional to \(D(rt)\) of degree six. If \(w_iR(rt_i)=D(rt_i)\), the resulting unnormalized weights are \(t_iR(rt_i)/V'(t_i)\); if \(w_iR(rt_i)=rt_iD(rt_i)\), they are \(R(rt_i)/(rV'(t_i))\). In either case their sum is zero by four-node interpolation, since the numerator polynomial has degree at most two. Thus \(\int_0^1 tD(rt)\,dt=0\).

But \(D=L_7'/56\), and \((x(1-x)L_7')'=-56L_7\). Integrating this latter identity from zero to the proper root \(r\) gives \(\int_0^r L_7(x)\,dx=0\). Integration by parts therefore gives
\[
        \int_0^1 tD(rt)\,dt
           = \frac{1}{r^2}\int_0^r xD(x)\,dx
           = \frac{L_7(r)}{56r}\ne0 .
\]
Indeed a common zero of \(L_7\) and \(L_7'\) at \(0<r<1\) is impossible by the same differential equation and the strictly lower vanishing order of its second-derivative term. This contradiction rules out the fifth dead head.

## Replay

The exact coefficient identities and determinant-free degree bounds are replayed independently. This packet is mathematical, not a standalone Lean theorem or a full width-20 exclusion.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
