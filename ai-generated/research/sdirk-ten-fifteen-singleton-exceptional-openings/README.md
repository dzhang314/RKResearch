# Two exceptional arithmetic openings are impossible in the seven-clock singleton chart

**Theorem.** Over a characteristic-zero field, a fifteen-stage strict SDIRK tableau of rooted-tree order at least ten with exactly one zero quadratic stage defect and exactly seven distinct abscissae among the other fourteen stages cannot have an arithmetic opening with normalized first gap \(u=1\) or \(u=2\).

The first gap is \(u=(c_2-\gamma)/\gamma\), where \(\gamma\ne0\) is the common diagonal. “Arithmetic opening” is the three-row branch with actual \(A_{32}\ne0\) and \(c_3-\gamma=2(c_2-\gamma)\). The conclusion concerns those two gaps and that clock count only. It neither excludes all seven-clock tableaux nor changes the unrestricted 15–17 interval. The proof is written mathematics with a finite exact replay, not Lean.

## 1. The first three abscissae and the last determine the clock polynomial

Apply the [singleton feasibility reduction](../sdirk-ten-fifteen-singleton-feasibility/README.md) at the pinned revision. The unique clean stage has abscissa \(a\), a root of the monic shifted Legendre polynomial \(L_5\), and the common diagonal \(\gamma\) is half the Gauss mass at \(a\). The first and last five physical stages have nonzero defect. All weights are nonzero, the last abscissa is \(1-\gamma\), and all stage pairs are distinct. Seven distinct nonzero-defect abscissae means that each of them has two distinct nonzero defect values and that the second polynomial \(T\) in that reduction is univariate.

Use normalized coordinates \(X=c/\gamma-1,\ Z=2g/\gamma^2\), and denote by \(r_0(s)=L_5(s)/(s-a)\) the degree-four trace in the original variable. Write \(\rho_0\) for the monic cubic orthogonal to degree at most two under the four-node Gauss measure with the mass at \(a\) removed. In normalized coordinates write
\[
\begin{aligned}
 r(X)&\coloneqq r_0(\gamma(1+X)),&
 \rho(X)&\coloneqq \rho_0(\gamma(1+X)),\\
 P(X,Z)&\coloneqq r(X)-Q_0(X)Z-qZ^2,&
 S(X)&\coloneqq\rho(X)+r(X)L(X),
 \qquad \deg Q_0\le2,\quad q\ne0,\quad \deg L\le3 .
\end{aligned}
\tag{1}
\]
Every nonzero-defect pair solves \(P(X,Z)=S(X)=0\). The coordinates \(X\) record numerical abscissae; they do not sort the physical stages.

The first three normalized abscissae are \(0,u,2u\), the last is \(L_\ast\coloneqq1/\gamma-2\). They are distinct and \(r\) is nonzero there (the replay checks both conditions for all possible \(a\)). Consequently \(L\) is uniquely obtained by interpolating the four values \(-\rho(t)/r(t)\) at those four abscissae. No residual variable enters this interpolation. The first three residuals lie on the line \(Z=f(X)\), where the remaining notation is
\[
\begin{array}{c|c|c|c}
u& f(X)& h & k_u(X)\\ \hline
1&1+X&1&(-X^2+4X-1)/2\\
2&1&0&1+2X-X^2
\end{array}
\tag{2}
\]
(The polynomials \(k_u\) are for the fifth-row test below.) All three taps below the diagonal of the first three rows of \(A/\gamma\) are \(u\), by the arithmetic three-row formula. Put \(U_0=Q_0+qf\). This polynomial has degree at most two and is determined by interpolating \(r(t)/f(t)\) at \(t=0,u,2u\), since those three pairs satisfy \(P=0\). In particular \(P(X,f(X))=r(X)-U_0(X)f(X)\) is fixed.

## 2. The fourth row must use the other defect at the clock \(h\)

Put \(N=A/\gamma-I\). In this proof polynomial formulas for \(N\) mean application of the actual strictly lower triangular matrix to the polynomial evaluations at the stage pairs. Let \(\kappa(X)=1+2X-X^2\) and \(\delta=Z-f(X)\). Equations (13) of the singleton reduction give
\[
 N1=X,\quad NX=\frac{Z-\kappa(X)}2,\quad
 NZ=\frac{XZ}{\kappa(u)},\quad
 NX^2=\frac{(X-1)(Z-\kappa(X))+X(Z/\kappa(u)-1)}3 .
 \tag{3}
\]
For these gaps one obtains \(N\delta=(X-h)\delta/\kappa(u)\). The first three stages have \(\delta=0\), so at the fourth either \(\delta=0\) or \(X=h\).

There are two useful pure grade-four vectors. With \(\widehat J p(X)=\int_{-1}^{X}p(t)\,dt\), both
\((I+N)X^3-\widehat J X^3\) and \((I+N)(XZ)\) lie in \(F_4=\operatorname{diag}(\mathbf Z)E_2\), since \(Z\) has zero scalar profile. Evaluating at the first three stages, with actual taps \(u\), fixes their quotients by \(Z\) on the line: they are, respectively, the polynomials \(p_u,b_u\) in
\[
 \begin{array}{c|c|c}
 u & p_u(X) & b_u(X)\\ \hline
 1 & (2X^2-X+1)/4 & X(X+2)/3\\
 2 & X^2+1/4 & X^2/2 .
 \end{array}
 \tag{4}
\]
Indeed each quotient on the line is of degree at most two, since \(E_2\) is the span of \(1,X,X^2,Z\). Three distinct evaluations determine it. Globally each respective quotient therefore differs from \(p_u,b_u\) by a constant multiple of \(\delta\), as an equality of polynomial evaluations multiplied by \(Z\).

On the first three stages \(X^3\) agrees with \(3uX^2-2u^2X\). Thus the fourth row reads \(NX^3=3uNX^2-2u^2NX\). If its pair were still on the line, its first pure grade-four identity, with (3)–(4), would give
\[
                -\frac{X(X-u)(X-2u)(X-3u)}4=0 .
 \tag{5}
\]
The first three roots repeat earlier pairs. But the replay verifies \(r(3u)-f(3u)U_0(3u)\ne0\), ruling out the last root. Hence the fourth pair is \((h,v)\), with \(v\ne f(h)\). It has \(v\ne0\) because the unique clean stage is at least sixth; neither a zero alternate value nor a duplicate pair is admitted. At this clock \(P(h,Z)=(f(h)-Z)(U_0(h)+qZ)\), so \(q=-U_0(h)/v\).

Reading the two pure identities at row four fixes the constants \(\alpha,\beta\) in
\[
 (I+N)X^3-\widehat J X^3=Z(p_u+\alpha\delta),\qquad
 (I+N)(XZ)=Z(b_u+\beta\delta).
 \tag{6}
\]
At this row use \(NX^3=3uNX^2-2u^2NX\) and \(N(XZ)=N(Xf)\), since \(XZ=Xf\) on every predecessor. Substitution into (3)–(4), followed by division by \(v\delta\ne0\) at the fourth row, gives
\[
                    \begin{array}{c|cc}
                    u &\alpha&\beta\\ \hline
                    1 &-1/v&2/(3v)\\
                    2 &-25/(4v)&1/(2v).
                    \end{array}
 \tag{7}
\]

## 3. The fifth row has no possible clock or defect

For the fifth row the earlier values of \(X^3\) still agree with \(3uX^2-2u^2X\), since the repeated fourth clock is among the first three. The earlier values of \(XZ\) now agree with \(Xf+h\delta\), including at the alternate pair. Therefore \(N\) at row five may act on these two expressions in (3), without assuming any further chronological rank. If row five were on the line, (5) would still forbid it. Otherwise substitution in the second identity of (6) gives \(Z=v k_u(X)\): its difference between the two sides is \(-2\delta(Z-vk_u(X))/(3v)\) for \(u=1\) and \(-\delta(Z-vk_u(X))/(2v)\) for \(u=2\).

After substituting \(Z=v k_u(X)\) in the first identity, the difference between its two sides is
\[
          \frac{(X-h)(v B_u(X)-R_u(X))}
               {8\ \text{if }u=1,\quad 4\ \text{if }u=2},
 \tag{8}
\]
where
\[
\begin{array}{c|cc}
u&B_u(X)&R_u(X)\\ \hline
1&4X^3-27X^2+48X-11&2X^3-18X^2+26X+22\\
2&29X^3-124X^2+103X+66&X^3-12X^2+15X+18 .
\end{array}
\]
At \(X=h\), \(k_u(h)=1\), so the pair would duplicate row four. Thus \(vB_u(X)=R_u(X)\). This assertion does not divide by \(B_u(X)\). On the same branch, substitution into \(P=0\) and use of \(q=-U_0(h)/v\) give
\[
 P(X,vk_u(X))=
 r(X)-U_0(h)k_u(X)f(X)
       +v k_u(X)\bigl(U_0(h)k_u(X)-U_0(X)\bigr)=0.
\]
Eliminating \(v\) by multiplication gives the degree-at-most-seven necessary equation
\[
 E(X)\coloneqq
 B_u(X)\bigl[r(X)-U_0(h)k_u(X)f(X)\bigr]
    +R_u(X) k_u(X)\bigl[U_0(h)k_u(X)-U_0(X)\bigr]=0.
 \tag{9}
\]

**Coincident abscissae.** At a first-three clock \(t\ne h\) we know \(r(t)=U_0(t)f(t)\), so \(P(t,vk_u(t))=(f(t)-vk_u(t))(U_0(t)-U_0(h)k_u(t))\). The first factor cannot vanish off the line. The second is nonzero by the replay. Thus this rules out the other defect at either of those clocks without assuming distinct abscissae. The repeated clock \(h\) was already handled by the literal pair test. Every other clock would be a common root of \(E\) and \(S/[X(X-u)(X-2u)]\). The replay shows that these two polynomials are coprime. This contradiction occurs by row five, before any new assumption on the subsequent stages.

## 4. What the finite arithmetic certifies

Run `python3 check.py` without optimization. In addition to checking the normalized polynomial identities over the rationals by a grid spanning their individual degrees, it verifies the following for each \(u=1,2\) and each of the five distinct reductions of \(a\), at **each** of the two split primes 269 and 1997:

* The Gauss and cubic-moment computations are defined. The half-weight is nonzero, the cubic moment system is invertible, the four interpolation abscissae are distinct, and the \(r(t)\), \(f(t)\) used as denominators and all Vandermonde denominators are nonzero.
* The line guard at \(3u\) and the two old-clock guards are nonzero.
* \(S\) and \(E\) both have degree seven, and the degree-four quotient of \(S\) by its first-three factors is coprime to \(E\).

For the transfer, take a prime over the split prime in the splitting field of the monic \(L_5\). Its coefficients have denominators prime to both primes; all reductions of its roots are distinct. Each algebraic number and every inverse needed to form the guarded polynomials is defined in the corresponding localization, because the denominators just tested are units there. The last coprimality check certifies a nonzero Sylvester resultant over characteristic zero, since the degrees are preserved and the residue resultant is nonzero. Nonzero residues also certify the line and repeated-clock guards. There is **no** reduction of an unknown alternate value \(v\), fifth abscissa, or tableau. One of the two primes would suffice; the second is an independent finite check.

### Pinned dependencies

Snapshot `e24c0724d003cdd87e46d5aaa1b973725913bfb4`. The exact source bindings are in `REFERENCE-SHA256SUMS`. The prior singleton reduction supplies the seven-clock structure and the actual end and grade identities; this proof does not rely on the separate exactly-two-zero exclusion. No edits to the source repository were made.
