# No marked fourteen-singleton tableau has one proper weighted clean row

**Scoped theorem.** Consider a real ordinary lower-triangular order-14 tableau of physical width 20 in the marked \(C(2)\) case \(c_s=1,\ b_s\ne0,\ e_6=13,\ e_7=15,\ e_{11}=19\). There cannot be fourteen singleton dirty labels, four literal joint-zero ghost axes, and exactly one nonterminal weighted clean row at a proper clock \(r\). This closes the singleton **proper-clean** case, not the unique clean origin or a repeated dirty label.

The [early proper-clean result](../dirk14-width-twenty-marked-c2-fourteen-live-one-proper-clean-early-exclusion/README.md) excludes at most four proper dirty predecessors of the clean. It also gives the actual rational head \(w_i=c_iP(c_i)/R(c_i)\) on dirty rows, with \(P=D/(x-r)\), \(D=L_7'/56\), \(R\) affine and nonzero at every dirty clock. Every earlier proper dirty has nonzero head, and the unique dirty origin is the literal first row. Use its genuine grade-six and grade-seven bands and physical terminal-normalized representative. The following arguments take place before the proper clean; all physical ghost axes may be cleared at grade six, not assumed pure in grade five.

## 1. An explicit fifth forces the resonance directly

Let \(z_1,\ldots,z_5\) be the first five proper dirty clocks in physical order; they are all nonzero and distinct. Restrict to this physical prefix and use grade-six \(f\in x\mathcal P_5\) plus an affine head multiple chosen to cancel the first three inputs when \(f/w\) there is affine. The genuine \(A\)-images at the fourth and fifth may then use only the fourth and fifth input values. Write \(\delta\) for the fourth diagonal.

Take divided differences of the true scalar primitive discrepancy, which is quadratic times the head at grade seven. At the fourth, the third divided difference of \((Jf-\delta f)/w\) on the first four is \(\eta\) times the second divided difference of \(f/w\) on the first three, for some scalar \(\eta\). This follows from cancellation of those first three inputs and the actual fourth diagonal. If the fifth diagonal is zero, the third divided difference of \(Jf/w\) on the first three and the fifth is a linear combination of the first-three second difference and the first-four third difference of \(f/w\). Indeed the only remaining physical input to that fifth then is the fourth.

Test both identities on \(x^k\), \(1\le k\le6\). Put
\begin{equation}
   U_4(x)\coloneqq\prod_{i=1}^4(x-z_i),\qquad
   U_5(x)\coloneqq(x-z_5)U_4(x),\qquad
   \Lambda(x)\coloneqq\delta-\eta z_4+\eta x.
\end{equation}
Using the divided-difference barycentric coefficients gives the first-four summation identity
\[
 \sum_{i=1}^4
   \frac{z_i}{w_iU_4'(z_i)}
   \{z_i\Lambda(z_i)\varphi'(z_i)+(2\Lambda(z_i)-z_i)\varphi(z_i)\}=0
   \qquad(\varphi\in\mathcal P_5).
\]
For the five-node identity, subtract the two third divided differences of \(Jf/w\) and divide by \(z_5-z_4\). The first-three second difference and first-four third difference on the other side then respectively have coefficient ratios \((z_i-z_4)(z_i-z_5)\) and \(z_i-z_5\) relative to the five-node weights. Thus the five-node summation has the same form, with \(U_5\), all five indices, and \((x-z_5)B(x)\) in place of \(\Lambda\), for an affine \(B\).

The four-node weights equal \((z_i-z_5)\) times the five-node weights at the first four. Compare the four-node identity on \(B\psi\) with the five-node identity on \(\Lambda\psi\), for \(\psi\in\mathcal P_4\). Their derivative terms in \(\psi'\) cancel. The difference is supported on the five actual nodes with factors
\[
          z_i\big((z_i-z_5)(\Lambda B'-B\Lambda'-B)(z_i)+\Lambda(z_i)\big).
\]
Interpolation at the five distinct nonzero nodes makes each factor vanish. At the fifth this gives \(\Lambda(z_5)=0\). If \(\eta=0\) then \(\Lambda=\delta=0\); the four-node moment identities would force four successive shifted moments to vanish and hence force the four nonzero weights to be zero. Thus \(\eta\ne0\) and \(\Lambda=\eta(x-z_5)\). The degree-at-most-two polynomial in the brackets vanishes identically, yielding
\[
                \eta(x-z_5)B'-(1+\eta)B+\eta=0 .
\]
Its linear term gives \(B\) constant, and its constant term gives \(\eta\ne-1\), \(B=\eta/(1+\eta)\). In particular the fourth is implicit, with \(\delta=\eta(z_4-z_5)\ne0\). This proves the resonance without any fixed-head quartic fit.

For the present one-proper-clean chart this resonance is impossible. Dilate by \(d=z_5\). The four- and five-node moments have the same respective parameters \(\sigma=1/\eta\) and \(\sigma+1\) as in the [late silent two-clean exclusion](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-late-exclusion/README.md). Its exclusion of \(\sigma=1,\ldots,7\) and its exact relation between the two collections of moments use only those paid recurrences and the four nonzero interior clocks distinct from one. Thus the actual normalized five-node moments are \((2)_j/(1-\sigma)_j\) through degree seven. Multiplying their weights \(t_i/(w_i V'(t_i))\) by \(P(dt_i)\) now gives a constant multiple of \(R(dt_i)/V'(t_i)\), since \(w_iR(dt_i)=dt_iP(dt_i)\). Because \(R\) is affine, those weights annihilate \(1,t,t^2\) by barycentric interpolation. These are exactly the three \(P\)-moment zeros used in the two-clean proof. Its differential equation and positive integral contradiction apply without change.

Consequently an explicit fifth is impossible in the present chart. If the fourth were implicit, the genuine grade-five cut on \(xV_3\mathcal P_1\) would force the hull \(xU_4\) to pass, as in the earlier proper-clean argument. Its commutator would then make the fifth explicit, since it first has a nonzero input at that fifth row. Thus **the fourth is explicit and the fifth implicit**.

## 2. The possible explicit fourth prefixes have a fixed finite description

Set \(d=z_4/r\), and now use the variable \(t=x/z_4\). By the [first-four cubic calculation](../dirk14-width-twenty-marked-c2-fourteen-live-one-proper-clean-early-exclusion/README.md#the-fourth-dirty-is-explicit), write
\begin{equation}
 \begin{aligned}
 U(t)&\coloneqq t^3-\frac{12t^2}{7-\sigma}
       +\frac{36t}{(7-\sigma)(6-\sigma)}
       -\frac{24}{(7-\sigma)(6-\sigma)(5-\sigma)},\\
 V(t)&\coloneqq(t-1)U(t),&
 w(t)&\coloneqq t^2\big((1-t)U'(t)+\sigma U(t)\big).
 \end{aligned}
\end{equation}
Here \(V\) has the actual first four proper nodes and the polynomial \(w\) agrees with their true heads up to common nonzero scale. The scalar \(\sigma\) now pertains to this explicit-fourth recurrence and avoids \(0,1,\ldots,7\); this \(\sigma\) is not the previously excluded five-node resonance parameter. Write \(P_*(t)=P(rd\,t)\). The two exact scalar moments are
\[
 \mathcal M_4(P_*)=\mathcal M_4(tP_*)=0,\qquad
                  \mathcal M_4(t^j)=(2)_j/(2-\sigma)_j \quad (j\le6).
\]
Their cleared equations in \(d,\sigma\), with \(P(x)=\sum_{j=0}^5 p_jx^j\), are
\[
             \sum_{j=0}^5 p_j (rd)^j (j+k+1)!
                  \prod_{m=j+k+2}^{k+6}(m-\sigma)=0,\qquad k=0,1 .
\]
Their exact resultant in \(d\), reduced modulo \(D(r)\), has degree 25 in \(\sigma\); dividing by
\(\sigma^5(\sigma-3)(\sigma-4)^2(\sigma-5)^3(\sigma-6)^4\) gives the exact degree-ten eliminant used below. Every division removes only guards already excluded.

## 3. Two independent fifth-clock conditions

Work in the degree-four quotient by \(V\). The affine denominator, now scaled consistently with \(w(t)\) on the first four, is
\begin{equation}
 R_*\coloneqq\operatorname{rem}_{V}(tP_*/w),\qquad
 Q_c\coloneqq\operatorname{rem}_{V}(J(tP_*)/w).
\end{equation}
Here division is in the polynomial quotient. It is legitimate since the first four are distinct and their \(w\)-values are nonzero. The genuine clean card gives a quadratic \(Q_c\): before the proper clean its column vanishes, so each primitive \(J(tP_*)\) must be a head multiple with the same quadratic. In particular at the fifth proper dirty the same column forces the polynomial \(R_*J(tP_*)-tP_*Q_c\) to vanish.

For another condition, use the true grade-six scalar inputs \(f=tV\) and \(tf=t^2V\), cleared on \(K\). They vanish at the original origin and through the first four proper dirties. Thus their first-four primitive values are head multiples, and at the fifth their only possible \(A\) contribution is the fifth diagonal times the corresponding input. Subtract \(t\) times the first primitive identity from the second at that node. The diagonal cancels; \(xJ-Jx=J^2\) gives the second polynomial \(R_*J^2f-tP_*(tQ_f-Q_{tf})\), where \(Q_f,Q_{tf}\) are the remainders of \(Jf/w,J(tf)/w\) modulo \(V\).

Direct polynomial division gives \(Q_f\) affine and \(Q_{tf}\) quadratic:
\[
 \begin{aligned}
 Q_f(t)&=-\frac{3\sigma-7}{15(\sigma-3)(\sigma-2)}
                       +\frac{t}{6(\sigma-2)},\\
 Q_{tf}(t)&=-\frac{7\sigma-13}{105(\sigma-3)(\sigma-2)(\sigma-1)}
       -\frac{(7\sigma-13)t}{42(\sigma-2)(\sigma-1)}
       +\frac{t^2}{7(\sigma-1)}.
 \end{aligned}
\]
So both polynomials just obtained have degree at most eight and are divisible by \(tV\) by their defining remainders and vanishing at zero. The fifth normalized clock is nonzero and distinct from the four roots of \(V\), and must be a common root of the two quotient cubics
\[
          \frac{R_*J(tP_*)-tP_*Q_c}{tV},\qquad
          \frac{R_*J^2(tV)-tP_*(tQ_f-Q_{tf})}{tV}.
\]

## 4. Exact fixed-place tower check

The original \(r\) is algebraic and integral at a place above 1237 or 1361, because \(D\) has unit leading coefficient there. Both primes split \(D\) into six distinct linear factors. At every one of those roots, the exact degree-ten eliminant for \(\sigma\) has unit leading coefficient and a squarefree reduction. Consequently \(\sigma\) is integral at the same place, and its reduction belongs to one of those irreducible factor fields. In each field the two scalar prefix moment polynomials in \(d\) retain degree five and have a monic linear gcd. Thus the original \(d\) is integral (its degree-five equation has unit leading coefficient), and its reduction is the unique root of that linear gcd.

All denominator guards for the displayed \(U\) and primitive formulas are units in these factor fields. The leading coefficients in the exact degree bounds are checked directly. The inverse of \(w\) modulo \(V\) exists in each factor field; equivalently the multiplication matrix by \(w\) on the monic quotient has unit determinant at the place. The original quotient remainders and the two cubics therefore have integral coefficients there and reduce to precisely the computed ones. At all 41 factor fields over the two primes, the two quotient cubics have degree three and are coprime. Their characteristic-zero resultant would be zero if the moving fifth dirty clock existed; its nonzero reduction contradicts this. The fifth clock itself need not be integral or reduced.

Thus the late placement is impossible as well, exhausting the indicated unique proper-clean singleton case.

## Replay

Both exact modes compute the characteristic-zero prefix eliminant and exhaust every fixed residue factor. The fifth-row coprimality is checked by Euclidean gcd or Sylvester determinant. The physical and moment arguments are mathematical and scoped, not a new standalone Lean theorem or an unrestricted stage-count improvement.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
