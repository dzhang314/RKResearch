# The calibrated six-label rank-one-head prefix is impossible

For the real width-19, order-twelve, wholly raw sixth-space chart specified below, the six immediately post-origin comparison rows cannot have distinct nonzero labels and nonzero seeds with the stated calibration. The noncritical branch uses the actual terminal marker; the critical branch has a shorter direct rank proof. All parts were independently audited. This is a scoped exclusion, not a new stage bound.

## The second comparison interchange

Use the [four-core Hermite gate](ERK12-FOUR-CORE-HERMITE-GATE.md), and assume also \(f_7\le9\). In the earlier-localized ERK12 chart this cap follows from \(\dim E_7\le15\) by the actual fourth adjoint, since the first five clock moments and the literal origin separate scalar polynomials of degree at most five modulo \(F_7\). Indeed a polynomial of degree at most five with zero constant term and these moments is zero by testing against itself divided by \(X\).

Assume that immediately after the literal origin the first six rows of the strict comparison have nonzero seeds and pairwise distinct nonzero labels \(1,r,s,d,e,f\), with \(F'(s)\ne0\) in the notation of the gate. Then
\[
                      B_{d,s}=B_{f,e}=0 .
\]
In particular both adjacent pairs can be interchanged in the comparison. This statement does not transfer an interchange across deleted physical rows.

The first zero is the gate. For
\[
       P\in X^2\mathcal P_4,\qquad P'(1)=P'(r)=0,
\]
write, in projected coordinates,
\[
 v_P=B\epsilon P'(c),\qquad
 D_P=B(C\epsilon P'(c)+v_P)-C v_P .
\]
Then \(D_P\in\pi F_7\). Indeed \(v_P\) lifts to grade six with model \(P\); every lift error lies in \(U\subset F_5\). The two advanced expressions have the same model by \((XP)'=XP'+P\). Both \(v_P,D_P\) vanish through \(d\), since \(P'(0)=P'(1)=P'(r)=0\) and \(B_{d,s}=0\).

The projection \(\pi F_7\) has dimension at most five, and its restriction to \(1,r,s,d\) has rank four. Use \(T(P')\) as in the gate, now with \(P\in X^2\mathcal P_5,\ P'(1)=P'(r)=0\). These four reads are the four values times the seeds. A polynomial in the kernel has double roots at \(0,1,r\) and further roots at \(s,d\), impossible through degree seven. Thus the \(D_P\) span at most a line.

Some \(D_P\) is nonzero at \(e\), where
\[
        (D_P)_e=B_{e,s}(s-e)\epsilon_s P'(s)
                   +B_{e,d}(d-e)\epsilon_d P'(d).
\]
The derivative values at \(s,d\) are free. If both taps were zero, row \(e\) would read none of rows \(s,d\). The proof of the first gate with \(e\) in place of \(d\) (all intervening taps zero at \(e\)) gives
\[
      b(s-1)(e-1)+a r^2(s-r)(e-r)=0 .
\]
Indeed \(v_e=0\) in that proof, and \(T(P')_e=\epsilon_e P(e)\) for every derivative vanishing at \(1,r\) in its interpolation space. The same affine polynomial already vanishes at \(d\). It cannot vanish identically because \(1\ne r\), \(s\notin\{1,r\}\), and \(a,b\) are not both zero.

Now take \(P'=X(X-1)(X-r)(X-s)(X-d)\). Then \(D_P\) vanishes at \(e\) and so is zero everywhere. At \(f\) this gives
\[
                    0=B_{f,e}(e-f)\epsilon_e P'(e),
\]
which proves the second zero. The argument is an exact rank implication only, not a stage-count theorem.

## The actual terminal marker and moment conditions

Use the rank-one-head four-core Hermite gate and its second-interchange corollary: ordinary order-twelve real strict width nineteen,
\[
 C U\subset U,\quad F_4\subset U\subset F_5=U+\mathbb Rw,\qquad
 (f_4,\dim U,f_5,f_6)=(3,4,5,7),\qquad f_7\le9,\quad \dim E_7\le15.
\]
Keep the stated distinct nonzero first six labels \(Y=(1,r,s,d,e,f)\) immediately after the literal origin of the strict comparison \(B=\pi AS\), all with nonzero seeds and \(F'(s)\ne0\). Here \(z\ne0\) is the original clock of its first nonzero label; divide all clocks and the matrix by \(z\). We have \(B_{d,s}=B_{f,e}=0\), and the secant forces the first two normalized head ratios to be nonzero. Scale the head so they are \(1,k\). Thus \(F(1)=1,F(r)=k\) in the Hermite gate.

Assume further that \(F_6\) is wholly raw and the seven living stages have distinct Lobatto clocks, including the literal origin and terminal one. The projected origin and all living sites are retained with seed one because \(U\) is raw. Write
\[
 D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1,\quad
 T(X)=XD_5(zX),\qquad JQ(X)=\int_0^X Q.
\]
Use the actual terminal marker \(T(c)-e_{19}/z\in F_6\) in normalized clocks, valid in the earlier-localized aligned chart by the terminal axis in \(E_6\) and the living values. The maps \(\pi,S\) are the chronological four-pivot projection and insertion in the gate, not an order-preserving tableau change.

### Double root

On the four labels \(Y_0=1,r,s,d\), let \(\lambda\) annihilate the values of
\[
             P\in X^2\mathcal P_4,\qquad P'(1)=P'(r)=0 .
\]
These evaluations form a three-space by Hermite interpolation on the first three labels. They give exactly the restriction of \(\pi F_6\) on \(Y_0\), after dividing each row by its seed. Indeed the corresponding primitive residual has those reads since \(B_{d,s}=0\). Being zero before the terminal, the projected terminal axis shows \(\lambda T=0\).

The polynomials \(Q\in X\mathcal P_6\) whose values on \(Y\) lie in the seed-divided restriction of \(\pi F_7\) form a space of dimension at most six: evaluation onto the six labels is surjective, has kernel dimension one, and \(\dim\pi F_7\le5\). That space contains the five-dimensional subspace
\[
      Q\in X^2\mathcal P_5,\qquad \lambda Q'=0 .
\]
The functional here is nonzero since derivatives run through \(X\mathcal P_5\). Indeed subtract a projected sixth pure from \(\epsilon Q'(c)\) to clear its first four nonorigin reads. The origin was already zero. Its strict advance is then zero on all six, by \(B_{f,e}=0\). Its model is \(Q\); the lift error lies in \(U\subset F_5\) so the projected residual lies in \(\pi F_7\). Both \(T\) and \(XT\) also belong by the terminal marker and its clock advance. Since \(T'(0)\ne0\), the displayed subspace exhausts the double-zero members, so \(\lambda (XT)'=0\). Hence \(z\) is a multiple root of \(\lambda[X D_5(ZX)]\) as a polynomial in \(Z\).

Equivalently, on \(X^2\mathcal P_4\) one may normalize
\(\lambda Q=Q'(r)-kQ'(1)\). Indeed the only evaluation kernel is the line of \(X^2(X-1)(X-r)(X-s)(X-d)\), and its derivative ratio is \(k\) by the secant. The derivative difference is nonzero on the full polynomial space and annihilates the three-space above. Applying this to \(XT'-T\) yields the label-independent equation
\[
                  r T''(r)-kT''(1)=0 .
\]

### Two supported columns

Put
\[
       G=J[X(X-1)(X-r)(X-s)(X-d)],\qquad H=JF .
\]
The columns \(u=B\,\epsilon G'(c)\) and \(v=B(B\,\epsilon F'(c))\) have grade at most six with models \(G,H\), respectively. Indeed lift errors are in \(U\subset F_5\), and \(B\epsilon F'(c)=\epsilon F(c)-\omega\) lifts to a grade-five column with model \(F\). These columns vanish through the six labels: the inputs vanish through the first four, and \(B_{f,e}=0\). The projected seventh space supported strictly after those six labels has dimension at most four, since \(\dim\pi E_7\le15-4=11\) and the origin and six labels detect all seven scalar directions through degree six. This space contains
\[
                  u,\ v,\ Cu,\ Cv,\ Bu,\ Bv,\ e_{19}.
\]
The terminal notation refers to the retained site.

On the five proper living nodes, the first four columns have the exact scalar values \(G,H,XG,XH\), since \(F_6\) is raw. Their restrictions span at most three dimensions, because the supported space also contains the independent terminal axis in its restriction kernel. Thus some nontrivial combination vanishes at these nodes. It has degree at most seven and a double zero at zero, so is proportional to \(XT\), possibly with zero multiplier. In particular the polynomial columns
\[
                         G,\ H,\ XG,\ XH,\ XT
\]
have rank at most four.

### The first nonzero pair read

For a polynomial \(P\), put \(M(P)_j=\int_0^1 t^j P(t/z)\,dt,\ 0\le j\le3\); these are the actual retained output-weighted clock moments, using the original clocks for the marks. The projected lifts of grade at most seven are paid because \(7+3\le11\) and \(U\) is raw. Write
\[
          L(P)=\det[\mathbf1,M(JG),M(JH),M(P)].
\]
This is a linear functional on the supported space by the physical moments; it kills \(e_{19}, Bu,Bv\). There is some nonterminal nonzero read of \((u,v)\): already \(G\) cannot vanish at all five proper nodes in addition to its double zero at the origin. At the first such read strictness also makes \(Bu,Bv\) zero. If \(L\) is nonzero on this space then \(e_{19},Bu,Bv\) are independent there and the two nonzero functionals with this common kernel are proportional. If not, the following identity is automatic. Thus in both cases
\[
                        L(G)L(XH)-L(H)L(XG)=0.
\]
This uses a first read, not an assumed clock or support placement. These are necessary conditions only; no restriction to \(k=r^3(6r^2-15r+10)\) has been made.

## Noncritical branch: exact elimination

Use the exact scope of the terminal and moment gates: real ERK12 at width 19 with seven distinct Lobatto living sites including the literal origin; the terminal marker, wholly raw \(F_6\) and both seventh-rank caps; an invariant four-dimensional \(U\) with \(F_4\subset U\subset F_5=U+\mathbb R w\) and \((f_4,f_5,f_6)=(3,5,7)\); the first six post-origin sites of the causal comparison have nonzero seeds at distinct nonzero normalized labels \(1,r,s,d,e,f\). Assume the calibrated ratio
\[
                      k=r^3 Q,\qquad Q=6r^2-15r+10 .
\]
We show \(s=1/2\) is necessary. No assumption that every such chart has the stated six-site prefix or calibration is made.

Indeed \(F'=-60X(2X-1)(X-1)(X-r)\). Suppose \(s\ne1/2\), so all three terminal and moment gates apply. Keep the scale \(z\ne0\), \(T(X)=X D_5(zX)\). Put \(\Sigma=s+d,\ \Pi=sd\). The secant gives
\[
 k(\Pi-\Sigma+1)+r^2(\Pi-r\Sigma+r^2)=0 .
\]
For polynomials through degree six with zero constant term, the normalized four-site functional has the form
\[
 \lambda P=P'(r)-kP'(1)+\nu P'(0).
\]
Since \(\lambda T=0,\ T'(0)=-1\), we have \(\nu=T'(r)-kT'(1)\). Apply this same formula to the vanishing input \(X(X-1)(X-r)(X-s)(X-d)\). Its derivative ratio at \(r,1\) is \(k/r\) by the secant, giving
\[
                r^2\Pi\nu+k(r-1)^2(\Pi-\Sigma+1)=0 .
\]
With \(v=\nu/(r-1)\), solution of the two linear equations yields
\[
 D=(Q+1)v+Q(r-1)^2,\qquad
 D\Pi=r Q(r-1)^2,\qquad D\Sigma=(Q+r)v+(1+r)Q(r-1)^2 .
\]
Here \(Q>0\), \(r\ne0,1\), so \(D\ne0\). These formulas use no sign of a clock.

The [exact replay](erk12-four-core-terminal-exclusion.py) forms three polynomials in \(\mathbb Q[r,z]\). First
\[
                L=(rT''(r)-kT''(1))/(-40r(r-1)z)
\]
vanishes by the double-root gate. Next scale \(G\) of the two-column gate by \(D\), so
\[
  G'=X(X-1)(X-r)(D X^2-(D\Sigma)X+D\Pi),\qquad
  H=JF=-4X^6+(6r+9)X^5-(15r+5)X^4+10rX^3 .
\]
The coefficient determinant \(A\) of \(G,H,XG,XH,XT\) on powers two through six vanishes by the five-node supported-column gate. Finally use the first-read gate for \(B=\ell(G)\ell(XH)-\ell(H)\ell(XG)\), with \(\ell(P)\) the three-column moment determinant on \(JG,JH,P\) for test weights \(z^7(1-t)t^j,\ j=0,1,2\), evaluated at \(X=t/z\). These are just successive moment differences killing the terminal column, followed by a nonzero common scaling.

Exact elimination gives, up to nonzero rational content,
\[
 \gcd(\operatorname{Res}_z(L,A),\operatorname{Res}_z(L,B))=
    r^{26}(r-2)^6(2r-1)(3r^2-3r-1).
\]
Since \(r\ne0\), adjoin \((r-2)(2r-1)(3r^2-3r-1)\) to \(L,A,B\); reduction over \(\mathbb Q\) now puts \(z\) in this ideal. This checks all exceptional leading-coefficient specializations together. The resulting \(z=0\) contradicts the first nonzero clock.

The conclusion is a prefix restriction. The critical \(s=1/2\) case is handled separately below; no unrestricted width-19 exclusion follows.

## Critical branch: a rank contradiction

Use the four-core Hermite gate for a strict real tableau with genuine pure spaces
\[
 CU\subset U,\qquad F_4\subset U\subset F_5=U+\mathbb Rw,\qquad
 (f_4,\dim U,f_5,f_6)=(3,4,5,7),\qquad f_7\le9 .
\]
In its causal comparison \(B=\pi AS,\ \epsilon=\pi\mathbf1,\ \omega=\pi w\), suppose the first six rows immediately after the literal origin have nonzero seeds at pairwise distinct nonzero clocks \(1,r,s,d,e,f\), normalizing as in the gate. Then the gate's Hermite polynomial \(F\in X^2\mathcal P_3\) satisfies \(F'(s)\ne0\). There is no need for a terminal marker, calibration, or rawness.

Indeed \(F\ne0\) by the first two detecting reads in the gate. Write \(J\) for integration from zero and \(H=JF\). The gate gives
\[
 v=\epsilon F(c)-\omega=B\epsilon F'(c),\qquad
 Cv=B(C\epsilon F'(c)+v).
\]
If \(F'(s)=0\), the first identity gives \(v=0\) through \(d\), since \(F'\) vanishes at \(0,1,r,s\). In row \(e\) only \(d\) can contribute, so the second identity gives \((e-d)v_e=0\). Thus \(v\) vanishes through \(e\).

Here are the projected columns, with their grades and scalar models:
\[
 \begin{array}{c|c|c}
 \text{grade at most}&\text{columns}&\text{models}\\ \hline
 5&v&F\\
 6&Cv,\ Bv&XF,\ H\\
 7&C^2v,\ CBv,\ B^2v&X^2F,\ XH,\ JH .
 \end{array}
\]
The first lift is \(F(c)-w\); multiplication by \(C\) respects the projection. Each strict advance \(B\) uses the zero-inserted lift, differing from the given lift by an element of \(U\subset F_5\); this preserves the displayed grades and integrates the model. All six columns vanish through \(e\). On such a prefix the model values therefore lie in the projected pure space at the listed grade, after dividing each retained row by its seed.

The polynomials \(F,XF,H\) are independent: least degree removes \(F\), and proportionality of \(XF\) and \(JF\) would force \(F\) monomial, impossible since \(F'(1)=0\). Their values remain independent at \(1,r,s,d,e\), since they have degree at most six and a double zero at the origin. Thus they account for the entire three-dimensional \(\pi F_6\) on this prefix after seed division. By the Hermite gate, the first three nonzero labels already detect \(\pi F_6\), so the three polynomials are independent on \(1,r,s\).

All six models now form a basis of \(X^2\mathcal P_5\). Indeed differentiate a relation \(P F+QH+\lambda JH=0\), with \(\deg P\le2,\ \deg Q\le1\), at \(1,r,s\). There \(F'=0\), so independence of \(F,XF,H\) forces \(P'+Q=Q'+\lambda=0\) as polynomials. The differentiated relation then gives \(PF'=0\) identically; all coefficients vanish. Consequently \(\pi F_7\) has rank five on the first five labels and is detected there, since \(\dim\pi F_7\le5\).

Finally set \(R'=X(X-1)(X-r)(X-s)(X-d),\ R=J(R')\) and \(v_R=B\epsilon R'(c)\). The grade-six lift has model \(R\), and
\[
 D_R=B(C\epsilon R'(c)+v_R)-Cv_R\in\pi F_7
\]
by \((XR)'=XR'+R\) and the same lift rule. It vanishes through \(e\), hence everywhere. Reading row \(f\) yields
\[
           (e-f)B_{f,e}\epsilon_e R'(e)=0,\qquad B_{f,e}=0.
\]
In the two original identities for \(v\), only \(d\) can now contribute at \(f\), giving \((f-d)v_f=0\). Thus the six columns vanish through \(f\). Their model values force rank six in \(\pi F_7\) on the six labels, contradicting the cap.

Under the genuine real four-core prefix hypotheses, the
[automatic calibration bridge](erk12-nineteen-aligned-earlier-localized-reconstruction/FOUR-CORE-CALIBRATION.md)
supplies the ratio used here. Both the one- and four-dirty-clock routes
retain the same first-six seeded distinct condition and the terminal and
raw-space hypotheses of this exclusion.
