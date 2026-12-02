# Original real DIRK14 M6 (2,2): the \(i=10\) actual rational head adds a finite scale and a common hull

**Exact scope.** Original real width-19 order-14 ordinary lower triangular RK, with the full-\(E_{11}\) \(M_6\) double gain, \((k,z)=(2,2)\), live numerical \(q,bw\), \(f_5=4,\ F_4=U_f\), thirteen heads, a common h-silent varying-\(u\) reverse clock, and the four actual shared raws \(\{3,10,14,18\}\). Use the [genuine degree-six mixture](../dirk14-m6-two-two-live-bw-common-clock-silent-i10-degree-six-source/README.md) for the remaining nonzero-tap cases. We add a **finite six-choice literal inverse scale** at fixed two normalized early parameters and an additional common-hull rank condition. These are necessary real conditions only, not a nonzero-tap exclusion or overall width change.

## 1. The fixed derivative and the actual scale

Normalize the reverse clock by the original nonzero third exterior inverse clock \(\gamma=y_{15}\), so its normalized value is 1 and the first two exterior normalized values are \(a,b\). Put \(\Sigma=a+b\), \(ab=\Sigma^2/(6-\Sigma)\), and \(U=(X-a)(X-b)(X-1)\), \(p_4=XU\), \(\varphi=J[X(X-a)(X-b)]\). The true fourth shared ratio is \(f(s)=\varphi(s)+A p_4(s)\), with \(A=\alpha_s\), where the normalized \(s=2A((9\Sigma-15)A+\Sigma)/\Delta\) and all its real guards have already been earned. In this normalized model fix \((\Sigma,A)\); ordering \(a,b\) does not affect their three-point interpolation.

Use the [sharp ordinary and head profile](../dirk14-m6-two-two-live-bw-no-extra-common-roots/README.md): the actual exterior head is \(W=-D/P\) on unmasked proper clocks, with \(D=L_7'/56\), \(P\ne0\) of degree at most two and \(\gcd(D,P)=1\) (no proper formal labels at thirteen heads). The only possible headed numeric forward origin has the same true ratio by its original \(bw,bw^2\) masses. At shared \(s\) the actually compensated ratio has intercept \(W(\theta)\), and at either actual preterminal repeat its head is nonzero with \(c=1\), as already paid. Choose the nonzero normalization \(k\) with the true \(f=r'/(\beta k)=\varphi\) on the first three exterior labels. Thus on the indicated actual heads
\[
         f(X)=\mathcal D_\gamma(X)/Q_\gamma(X),\qquad
          \mathcal D_\gamma(X)=D(1-\gamma X),\quad
          Q_\gamma(X)=-k\lambda P(1-\gamma X).
\]
The normalization \(k\) here is for the scaled \(\varphi\). We do not assign this \(f\)-value to the literal terminal or pure origin. The genuine polynomial \(Q_\gamma\) is coprime to \(\mathcal D_\gamma\) by the third-clock affine substitution. It is uniquely interpolated in degree at most two by
\[
          Q_\gamma(t)=\mathcal D_\gamma(t)/\varphi(t)
                         \qquad (t=a,b,1),
\]
with all three primitive and actual head denominators nonzero.

At the actual shared fourth site it also satisfies \(\mathcal D_\gamma(s)=f(s)Q_\gamma(s)\). This is a polynomial equation in the **actual unnormalized third scale \(\gamma\)** of degree at most six. It cannot be the identically zero equation for any fixed allowed \((\Sigma,A)\). Indeed \(D(1-\gamma X)=D(\gamma X)\) by the fixed derivative symmetry, with the first four ascending coefficients \(1,-27,225,-825\) all nonzero. Let \(\mathscr L(T)\) be the linear functional \(T(s)\) minus \(f(s)\) times the quadratic interpolation at \(s\) of \(T(t)/\varphi(t)\) at \(a,b,1\). If the first four coefficients vanished then \(\mathscr L\) would kill \(1,X,X^2,X^3\), hence \(U\). But \(\mathscr L(U)=U(s)\ne0\). Thus there are at most six real possibilities for \(\gamma\) at fixed \((\Sigma,A)\), even when a leading coefficient drops. The true nonzero scale, clock distinctions, nonzero denominators and all original cap checks still have to hold at a possible root; this assertion is not a converse.

## 2. A nonzero companion polynomial at every actual extra head

Use the actual signed pair \(m,R\) and genuinely degree-six \(F=m\varphi+R p_4\) of the degree-six source. Write
\[
       V(X)=\frac{\mathcal D_\gamma(X)-Q_\gamma(X)\varphi(X)}{U(X)},
        \qquad K(X)=XQ_\gamma(X)R(X)-m(X)V(X).
\]
The first quotient is exact polynomial division by the three distinct early measured roots, of degree at most three. Thus \(K\) has degree at most five. At all the extra **nonzero** actual head labels, including \(s\), the measured \(\alpha_X=(f(X)-\varphi(X))/p_4(X)\) equals \(V(X)/(XQ_\gamma(X))\), with both denominators genuinely nonzero there. Hence \(K=0\) at these labels because \(R=m\alpha\). This argument does not divide by \(m(X)\), which may vanish.

There is no identically zero \(K\), including all possible leading drops of \(m,R,Q_\gamma\). The exact polynomial identity is
\[
                        U K=Q_\gamma F-m\mathcal D_\gamma .
\]
If \(K=0\), coprimality yields \(Q_\gamma\mid m\), so \(F=(m/Q_\gamma)\mathcal D_\gamma\). Since \(F\) and \(\mathcal D_\gamma\) each have actual degree six, the multiplier is a nonzero constant. But \(F(0)=0\) and \(\mathcal D_\gamma(0)=D(1)=1\), contradiction. This pays nonzero \(K\) without a lower-degree head assumption or a residue calculation at an unknown pole. Its degree-five coefficient is \(Q_{\gamma,2}F_6-429\gamma^6 m_2\), obtained by comparing the top degree eight in the exact identity.

## 3. Actual common roots, not just the first post-shared root

Keep \(V_4\) and the independent actual raw13 comparison \(G_4\) of the degree-six source. The former is the actual \(Q_5/T_A\) after using the true cubic primitive coefficient at \(s\).

* **Eight distinct labels.** Set \(K_4=K/(X-s)\), exact, nonzero, degree at most four. The three subsequent **actual distinct exterior clocks** \(x,y,v\) of raw13/12/11 are common roots of \(V_4,K_4\). Hence they have the simple cubic \((X-x)(X-y)(X-v)\) as a common divisor. In particular the coefficient row space of the padded degree-\((4,4)\) Sylvester matrix has dimension at most five: all its rows represent polynomials of degree at most seven divisible by a fixed cubic. This condition retains a possibly zero \(V_4\) or lower factor degree, and is stronger than a one-root resultant. If the above top coefficient of \(K\) vanishes, \(K_4\) is exactly degree three, proportional to that actual hull. Also \(K_4(0)=m(0)/(sU(0))\); if this is zero, it is instead exactly degree four, with the four true roots \(0,x,y,v\). These two guards are incompatible, not deleted by evaluating at a nonhead. The actual first exterior root \(x\) in the common cubic additionally satisfies \(G_4(x)=0\); no claim makes other roots interchangeable in the physical order.
* **Raw12 or raw11 terminal repeat.** The promoted \(m=X\tilde m\) has exact factor \(X\). Thus \(K_3=K/[X(X-s)]\) is exact, nonzero, degree at most three. The degree-six source already proved \(V_4(0)=0\) from the **measured** repeat's cubic head \(\mathcal L_3(0)=0\), so \(V_3=V_4/X\) is polynomial of degree at most three. The two actual post-shared **nonzero** exterior labels give two common roots of \(K_3,V_3\). Thus the padded degree-\((3,3)\) Sylvester rows have rank at most four (they are multiples of the common degree-two hull). If the degree-five coefficient of \(K\) vanishes, \(K_3\) is exactly degree two, proportional to that actual hull. The original repeat has nonzero \(w\), so \(Q_\gamma(0)\ne0\) here. Raw13 is separately nonzero and still supplies the genuine \(G_4(x)=0\); we do not equate the two actual inverse-zero rows or claim that choosing a polynomial root at 0 creates a new weighted output.

These are necessary algebraic rank restrictions for each literal placement. They do not by themselves control all real parameters at which the common hull exists or decide which real root occurs first. In particular they do not imply a new width bound.

## 4. Replay

Both standard-library modes verify the two pinned mathematical prerequisites, compute the exact fixed-D scalar coefficient functional in the quotient by \(U\) (using independent Euclidean or linear-fit procedures), and check the coefficient/rank bookkeeping by exact rational polynomial and matrix arithmetic. The proof that the true scale polynomial is never identically zero is analytic and does not rely on the sample. No Lean run or remote write is used.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
