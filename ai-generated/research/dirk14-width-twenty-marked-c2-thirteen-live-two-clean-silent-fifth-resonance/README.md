# A silent singleton fifth band forces a nonzero-clock fifth resonance

**Scope.** Consider a real ordinary lower-triangular order-14 tableau of physical width 20, in the marked \(C(2)\) chart \(c_s=1\), \(b_s\ne0\), \(e_6=13\), \(e_7=15\), \(e_{11}=19\). Assume thirteen singleton dirty rows, the two actual nonterminal weighted clean rows, four literal joint-zero ghost axes \(K\), and the **silent** case \(F_5\subset K\), \(f_5=3\). If at least five actual dirties precede the proper clean, the fifth dirty clock is nonzero and its diagonal is zero. The effective endpoint of the first-four scalar identities must be exactly that fifth clock, and the actual tap from the fourth to the fifth is nonzero with the formula below. This note does not exclude the resulting resonance or treat a proper clean following only three or four dirties.

The [fifth-rank dispatch](../dirk14-width-twenty-marked-c2-live-fifth-rank-dispatch/README.md) pays the marked flag and the silent-band geometry. Use the actual terminal-normalized representative with zero last column. The first clean row is the literal first origin. The other clean is at a proper fixed Lobatto root \(r\). As in the [singleton head mesh](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-single-cut/README.md#1-the-genuine-cutoff-is-one-scalar-condition-on-the-input-not-on-the-polynomial-alone), the clean cardinals force \(F_6=K+\mathbf w\mathcal P_1(\mathbf c)\) and \(F_7=K+\mathbf w\mathcal P_2(\mathbf c)\), with \(\mathbf w=P(\mathbf c)\) on dirties and zero on both clean rows, \(K\), and the terminal. This uses the two genuine grade-six cardinals and not the existence of a visible fifth head. Here \(D=L_7'/56\), \(P=D/(x-r)\), and \(Jf(x)=\int_0^x f(t)\,dt\). All dirty predecessors of the proper clean have nonzero \(P\)-values by its actual column \(J(xP)+P\mathcal P_2\) and the [ordered distinct-root primitive guard](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-complete/README.md#1-an-explicit-fourth-row-gives-proportional-divided-differences). The full literal \(K\) refund is available in grade six, not in grade five.

## 1. The fourth dirty is implicit and any nonzero-clock fifth dirty is explicit

Suppose at least five dirties precede the proper clean, and denote their first five clocks by \(z_1,\ldots,z_5\) in physical order. The first four clocks are nonzero. Otherwise the inputs \(x\prod_{i=1}^3(x-u_i)\mathcal P_2\), for the first three nonzero dirty clocks \(u_i\), vanish through that dirty origin and those first three proper dirties after the true grade-six \(K\) refund. The primitive reads at the three proper clocks have rank three by four distinct double roots in degree at most seven. The additional zero primitive at the dirty origin, with \(P(0)\ne0\), cuts the true quadratic band to dimension two. This argument does not require an explicit diagonal at the origin, since the scalar inputs themselves vanish there.

The fourth dirty has diagonal \(\delta\ne0\). An explicit fourth is excluded by the [fixed-head cubic obstruction](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-complete/README.md): its proof uses only the stated fixed \(P\), the full grade-six refund, the true sixth and seventh bands, and the first-four chronology. It makes no use of the fifth-grade head once the explicit fourth is given.

To see what this implies for the fifth, let
\begin{equation}
 V_j(x)\coloneqq\prod_{i=1}^j(x-z_i),\qquad j=3,4,5.
\end{equation}
There is one homogeneous grade-five cut on scalar inputs \(p\) of degree at most five: the quadratic coefficient of the dirty outside part of \(A(p(\mathbf c)|_K)\) must vanish. Here \(p(\mathbf c)|_K\) is regarded as supported on the actual ghost axes. This cut is linear in \(p\), and passing it makes the principal primitive discrepancy affine in the head instead of quadratic. On this cut the principal commutator \(CA-AC-A^2\) has a quadratic head multiplier: the first primitive has the affine allowance, the second applications have the true grade-six refund, and \(xJ-Jx=J^2\) cancels the scalar terms. The principal array retains the two clean rows and all dirty rows, and is not a smaller order tableau.

On \(xV_3\mathcal P_1\), every on-cut input vanishes at the initial clean and the first three dirties; hence its commutator vanishes at those three live heads and its quadratic multiplier is zero. The nonzero fourth diagonal forces every such input to vanish at \(z_4\). Therefore the cut on this two-dimensional space is a nonzero multiple of evaluation at \(z_4\). It follows that \(xV_4\) passes the cut. Its commutator similarly forces the fifth diagonal to vanish whenever \(z_5\ne0\). If \(z_5=0\) this particular argument does not justify any fifth diagonal assertion.

## 2. The first-four recurrence and the two possible fourth-hull fits

Use scalar inputs \(f\in x\mathcal P_5\) whose values \(f/P\) on the first three dirties agree with an affine polynomial. Add the opposite affine head multiple and clear the actual \(K\) axes. The input vanishes on the first three dirties and on the initial clean; at the fourth its \(A\)-image is \(\delta\) times its fourth value. Comparing the true quadratic primitive error at the first four therefore shows that the third divided difference of \((Jf-\delta f)/P\) on the four nodes vanishes. This third divided difference, as a functional on all \(x\mathcal P_5\), is a multiple \(\eta\) of the second divided difference of \(f/P\) on the first three nodes.

Define
\begin{equation}
 \Lambda(x)\coloneqq\delta-\eta z_4+\eta x,\qquad
 \omega_i\coloneqq\frac{1}{P(z_i)V_4'(z_i)},\qquad
 T_i\coloneqq\frac{z_i^2 V_4'(z_i)}{P(z_i)}
 \quad(1\le i\le4).
\end{equation}
The two divided differences differ in their node coefficients by the factor \(z_i-z_4\). Applying their identity to \(x^k\) for \(1\le k\le6\) gives the exact identity
\[
 \sum_{i=1}^4 \omega_i z_i
 \big[z_i\Lambda(z_i)\varphi'(z_i)
          +(2\Lambda(z_i)-z_i)\varphi(z_i)\big]=0,
       \qquad \varphi\in\mathcal P_5 .
\]
In particular, taking \(\varphi=V_4\ell\) for \(\ell\in\mathcal P_1\) shows that the values \(\Lambda(z_i)T_i\) are affine in \(z_i\): their barycentric weights with denominator \(V_4'(z_i)\) annihilate the two-dimensional affine space, and the two-dimensional space of affine numerators gives the entire kernel.

Now take the four-dimensional space of \(f\in x\mathcal P_5\) whose \(f/P\) values on the first **four** dirties are affine. The dimension follows from surjectivity of scalar evaluation on those four distinct nonzero clocks. After adding the opposite affine head multiple and clearing \(K\), these inputs vanish through the fourth. If \(z_5\ne0\), its diagonal is zero and the \(A\)-images vanish through the fifth. The \(Jf\)-values on the first five dirties therefore lie in the quadratic band and have rank at most three. In their kernel the primitive is a multiple of \(x^2V_5\) by degree and double vanishing at zero. The kernel is nonzero, so \((x^2V_5)'\) itself lies in the four-dimensional scalar input space. In particular \((z_i-z_5)T_i\) is affine on the first four.

If \(\Lambda\) and \(x-z_5\) are relatively prime, these two affine value conditions force \(T_i\) to be constant: cross-multiply the two affine numerators to obtain a polynomial identity of degree at most two on four distinct nodes. Divisibility by \(x-z_5\) then makes the numerator of \((z_i-z_5)T_i\) a constant multiple of \(x-z_5\). This includes the case of constant \(\Lambda\); it is nonzero because then \(\eta=0\) and \(\delta\ne0\).

For a fifth dirty origin, the same scalar space gives \(A\)-image zero through the fourth. The fifth image is its own diagonal times the affine-head value there. If that diagonal is zero, the zero primitive at the fifth cuts the quadratic band to dimension two. The evaluation kernel of \(Jf\) on the first four then contains the derivatives of both \(x^2V_4\) and \(x^3V_4\), because those primitives span the entire degree-bounded kernel. Both \(T_i\) and \(z_iT_i\) are affine, so \(T_i\) is constant.

If instead the fifth-origin diagonal is nonzero, the first four primitive reads still have a nonzero kernel. Take a nonzero input in it, with primitive \(x^2V_4(\alpha+\beta x)\). Its pure error multiplier vanishes on the first four live heads, so vanishes at the dirty origin. Since the origin diagonal is nonzero and \(P(0)\ne0\), the affine input compensation there is zero. Thus \(T_i(\alpha+\beta z_i)=\kappa z_i\) for a nonzero \(\kappa\). Cross-multiplying by \(\Lambda\) gives a degree-at-most-two polynomial identity on the first four nodes. The factor \(\alpha+\beta x\) is therefore proportional to either \(x\) or \(\Lambda\) (a constant factor is possible only when \(\Lambda\) is constant). The alternatives are:
* all \(T_i\) constant;
* all \(\Lambda(z_i)\ne0\) and \(T_i\) proportional to \(z_i/\Lambda(z_i)\).

## 3. Neither fourth-hull fit is possible for the fixed head

We use the elementary identity
\[
 \sum_{i=1}^4
 \frac{h'(z_i)-h(z_i)V_4''(z_i)/V_4'(z_i)}{V_4'(z_i)^2}=0
       \qquad(\deg h\le6);
\]
the summands are the coefficients of the simple poles of \(h/V_4^2\), and their sum vanishes by its \(O(x^{-2})\) expansion at infinity.

Write \(\Lambda=a+b x\). If \(T_i\) is constant, the first-four recurrence becomes, up to the same nonzero factor, the sum of \(\Lambda\varphi'+(2\Lambda/x-1)\varphi\) at the nodes with weights \(1/V_4'(z_i)^2\). Subtract the displayed identity with \(h=\Lambda\varphi\) and use interpolation in \(\varphi\). This gives at each node
\[
 z_i\Lambda(z_i)V_4''(z_i)+(2a+(b-1)z_i)V_4'(z_i)=0 .
\]
In the second fit, substitute \(T_i\) proportional to \(z_i/\Lambda(z_i)\) in the recurrence and set \(\varphi=x\psi\). Subtract the identity with \(h=\Lambda^2\psi\). The same calculation gives \(3a\) in place of \(2a\). Thus in either case, writing \(j=2\) or \(3\) respectively, the quartic satisfies
\[
 x(a+b x)V_4''+\big(ja+(b-1)x\big)V_4'-(16b-4)V_4=0 .
\]
The leading coefficient verifies the last term, since the expression before subtracting it is degree at most four and vanishes at all four nodes.

If \(a=0\), the constant coefficient forces \(b=1/4\), because \(V_4(0)\ne0\). The other coefficient equations give \(V_4=x^4+\mathrm{const}\), impossible at four distinct real roots. If \(b=0\), dilate by \(d=a\ne0\). The monic quartics are respectively the \(j=2,3\) Laguerre solutions \(W=t^4-20t^3+120t^2-240t+120\) and \(W=t^4-24t^3+180t^2-480t+360\). The required head multiples along them are respectively \(t^2W'\) and \(tW'\), up to nonzero scaling.

In the remaining case put \(d=-a/b\ne0\) and \(\sigma=1/b\). After dilation, the quartic satisfies
\[
 t(1-t)W''+\big(j-(1-\sigma)t\big)W'+4(4-\sigma)W=0 .
\]
The coefficient equations determine its monic version, with denominators \(7-\sigma,6-\sigma,5-\sigma,4-\sigma\) all nonzero. Its fixed-head fit is \(P(dt)\) proportional modulo \(W\) to \(t^2W'\) for \(j=2\), or to \(t(1-t)W'\) for \(j=3\). For \(j=3\), \(\sigma=1\) yields \((t-1)^4\), and \(\sigma=3\) yields \(t^4-6t^3+15t^2-20t+15\), which is strictly convex and has at most two distinct real roots. Both are excluded.

In each of the four fits, match the constant and linear coefficients of the multiple of the quartic, then compare coefficients of degrees two through five. In the \(j=3\) cases first subtract the required multiple of \(tW\) from the linear coefficient of the proposed head term. The three resulting algebraic equations have dilation degrees \(3,4,5\). Their exact resultants in \(d\), reduced modulo \(D(r)\), exclude all four fits:
* For \(j=2\) Jacobi, removing \((\sigma-4)^2(\sigma-5)^3\) leaves two exact resultant quotients of degrees \(7,10\).
* For \(j=3\) Jacobi the additional removed factor is \(\sigma-3\), with remaining degrees \(6,9\).
* Both pairs are degree preserving and coprime at all six reductions of \(r\) at each of 1237 and 1361. The Laguerre resultants are nonzero at those same places.

This is a nonzero characteristic-zero resultant check: the degrees are preserved, all coefficients are integral at the checked primes, and \(D\) has unit leading coefficient there. No moving clock is assumed to have an integral reduction. Thus the fifth dirty origin is impossible, and for a nonzero fifth the only surviving alternative is \(\Lambda(z_5)=0\).

## 4. The actual fifth tap in the remaining resonance

In this remaining case \(\eta\ne0\), \(\Lambda(x)=\eta(x-z_5)\), and \(\delta=\eta(z_4-z_5)\). Define
\begin{equation}
 \gamma\coloneqq \frac{A_{54}P(z_4)V_3(z_4)}{P(z_5)V_3(z_5)},
\end{equation}
where \(A_{54}\) denotes the actual tap from the fourth dirty to the fifth dirty. The third divided difference of \(Jf/P\) on the first three nodes together with \(z_5\) is \(\gamma\) times the third divided difference of \(f/P\) on the first four, modulo the second divided difference on the first three. This follows as in Section 2: cancel the first three inputs, and use the explicit fifth, whose only possible remaining input is the fourth.

Subtracting the two third divided differences and dividing by \(z_5-z_4\) gives the fourfold divided difference of \(Jf/P\) on all five. In its corresponding five-node recurrence the scalar multiplier is a quadratic of the form \((x-z_5)B(x)\), with \(B\) affine and \(B(z_4)=(\gamma-\delta)/(z_5-z_4)\). Use the first-four recurrence on \(B\psi\) and the five-node recurrence on \((x-z_5)\psi\), for \(\psi\in\mathcal P_4\), subtracting \(\eta\) times the latter. The coefficients of \(\psi'\) cancel. The fifth terms vanish and interpolation at the first four gives the identity
\[
       \eta(x-z_5)B'-(1+\eta)B+\eta=0 .
\]
Its linear coefficient makes \(B\) constant, and its constant term gives \(\eta\ne-1\), \(B=\eta/(1+\eta)\). Consequently
\[
          \gamma=\frac{\delta\eta}{1+\eta}\ne0.
\]
Equivalently, the five-node moment recurrence has the same endpoint \(z_5\) and reciprocal scalar parameter \(1+\sigma\), with \(\sigma=1/\eta\). This leaves a genuine resonance, not a feasible tableau or a new unrestricted lower bound.

## Replay

The two exact modes derive the four coefficient systems, use independent first-resultant algorithms, and verify the fixed-degree finite-place units. The stage argument is mathematical, not a new standalone Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
