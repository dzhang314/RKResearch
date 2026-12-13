# A star opening at three singleton labels delays the fourth singleton

**Result.** Consider a fifteen-stage strict SDIRK tableau of rooted-tree order at least ten over a characteristic-zero field. Suppose exactly one quadratic stage defect vanishes, and the fourteen nonzero-defect (dirty) stages have nine distinct abscissae. If the first three physical rows form a star and lie at three singleton dirty labels, then the fourth singleton cannot be row four or five. Its normalized abscissa is determined by the clean Gauss node, independently of the star's first gap.

In particular, if the unique clean stage is physical row nine, apply the result in reversed chronology. The six dirty predecessors of the clean stage use at least two distinct doubled labels, whether or not the opening is a star. With the above star and three singletons, if the remaining singleton is in those six rows, it is row six and rows four and five use different doubled labels. Neither exclusion uses a sign assumption on the dirty weights or identifies numerical order with stage chronology. This is a scoped written proof with exact replay, not a Lean result or a change to the real interval 15–17.

## 1. The fourth singleton's clock is fixed by the clean Gauss node

Use the [singleton feasibility reduction](../sdirk-ten-fifteen-singleton-feasibility/README.md) in the chosen chronology. The first five stages have nonzero defect. A star means the actual third row has zero tap to row two. Let \(a\) be the clean abscissa, \(\gamma\) its Gauss half-weight, \(X=c/\gamma-1\), \(Z=2g/\gamma^2\), and \(N=A/\gamma-I\). All equations involving \(N\) are equations on evaluated stage columns. The trace of the first complete-intersection equation in these coordinates is
\[
 r(X)\coloneqq r_0(\gamma(1+X)),
 \qquad r_0(c)\coloneqq L_5(c)/(c-a),
 \tag{1}
\]
where \(L_5\) is monic shifted Legendre. The full polynomial is \(P(X,Z)=r(X)-ZQ_0(X)-qZ^2\), with \(\deg Q_0\le2\) and \(q\ne0\).

There are five doubled labels and four singleton labels among the dirty stages. The [nine-clock factorization](../sdirk-ten-fifteen-nine-clock-signs/README.md) makes the second equation \(D(X)(Z-f(X))=0\), with \(\deg f\le2\). A dirty pair at a doubled label cannot also lie on \(Z=f(X)\): both factors would vanish and the second equation would have zero gradient, contrary to the simple intersections. Singletons are all on the graph. In a star, write
\[
 w\coloneqq 2-u,\qquad
 \kappa(X)\coloneqq 1+2X-X^2,\qquad k\coloneqq\kappa(u).
 \tag{2}
\]
The first three pairs are \((0,1),(u,k),(w,k)\); their clocks are distinct, and \(k\ne0\) since the second row is dirty. As these three are singleton labels, \(f=\kappa\).

Let \(v\) be the normalized clock of the fourth singleton and set \(U(X)\coloneqq X(X-u)(X-w)\). The polynomial \(P(X,\kappa(X))\) has degree at most four, and has the four distinct roots \(0,u,w,v\). It is nonzero: its remainder modulo \(\kappa\) is \(r\bmod\kappa\), whose constant coefficient in \(X\) is checked nonzero below. It follows that \(P(X,\kappa(X))=\lambda U(X)(X-v)\) for \(\lambda\ne0\). Modulo \(\kappa\), one has \(U(X)\equiv kX\) and \(X(X-v)\equiv1+(2-v)X\). Consequently
\[
 R_0+R_1X\coloneqq r(X)\bmod\kappa(X),
 \qquad
 R_0=\lambda k,\qquad v=2-\frac{R_1}{R_0}.
 \tag{3}
\]
In particular, the verified guard \(R_1+4R_0\ne0\) rules out \(v=6\).

## 2. The fifth row could reach the remaining singleton only at clock 6

Put \(\delta\coloneqq Z-\kappa(X)\). The primitive identities on \(1,X,X^2,Z\) in the singleton reduction give
\[
 \begin{aligned}
 NX&=\delta/2,\\
 NX^2&=\bigl((X-1)\delta+X(Z/k-1)\bigr)/3,\\
 N\delta&=\bigl(((k+4)X-4k)\delta-4U(X)\bigr)/(3k).
 \end{aligned}
 \tag{4}
\]
For the last equality, use \(NZ=XZ/k\), \(N1=X\), and \(X(\kappa(X)-k)=-U(X)\). The strict triangularity of \(N\) makes \(N\delta=0\) at row four. Were row four a singleton, (4) would force one of the existing three clocks, repeating a singleton pair. So row four is doubled; call its clock \(s\), and its nonzero \(\delta\)-value \(d\). This clock differs from the first three, and (4) gives
\[
             ((k+4)s-4k)d=4U(s).
 \tag{5}
\]

Suppose row five were the remaining singleton. The two genuine pure grade-four columns are
\[
  (I+N)(XZ),\qquad (I+N)X^3-\widehat J X^3,\qquad
  \widehat J p(X)\coloneqq\int_{-1}^X p(t)\,dt .
 \tag{6}
\]
They lie in \(F_4=\operatorname{diag}(\mathbf Z)E_2\), since \(Z\) has zero scalar representative and \(A/\gamma\) represents \(\widehat J\). Their quotients on the graph are degree at most two and fixed by the first three rows. The raw \(N\)-terms on \(XZ\) and \(X^3\) at those rows are zero: only the first clock \(0\) is tapped in rows two and three. The quotients on the graph are, respectively, \(X\) and the polynomial
\[
 p_3(X)\coloneqq
       \tfrac14\bigl(1-2X+(k+4)X^2/k\bigr).
 \tag{7}
\]
For the second interpolation, the identity \(X^3-\widehat J X^3-\kappa(X)p_3(X)=XU(X)/k\) verifies all three values at once.

At the first four rows the exact equality of evaluated inputs
\[
                    XZ=kX+\bigl(s-U(s)/d\bigr)\delta
 \tag{8}
\]
follows from \(XZ-kX=X\delta-U(X)\). Thus at row five, \(N(XZ)\) equals \(N\) applied to the right-hand side. At a singleton this term is zero by the first quotient in (6), while \(NX=0\) and \(N\delta=-4U(v)/(3k)\ne0\) by (4). Hence \(sd=U(s)\). Together with (5) and \(k,d\ne0\) this gives \(s=4\).

On the same four predecessor rows, \(X^3=2X^2-uwX+(U(s)/d)\delta\), so the second quotient in (6) at row five reads
\[
 \begin{aligned}
 0&=v^3-(\widehat J X^3)(v)-\kappa(v)p_3(v)
                 +2(NX^2)_5-uw(NX)_5+4(N\delta)_5\\
  &= (v-6)U(v)/k .
 \end{aligned}
 \tag{9}
\]
Indeed at the graph, \((NX^2)_5=-U(v)/(3k)\). Since \(v\) does not repeat an earlier singleton clock, \(v=6\), contradicting (3). This argument does not assume where the alternate pair at \(s\) occurs.

## 3. Consequence of the rank-six prefix at physical row nine

With the clean point at original row nine, the weighted transpose in the singleton reduction puts it at row seven, reflects the clocks, and rescales all quadratic defects by one nonzero factor. It therefore preserves the counts of distinct dirty labels and of zero defects. The [row-ten obstruction](../sdirk-ten-fifteen-singleton-row-ten/README.md) proved that this seven-stage prefix must have \(E_3\)-rank six. Moreover the prefix commutator \(M=CA-AC-A^2\) is invertible, and \(ME_3=F_5=GE_3\), where \(G=\operatorname{diag}(\mathbf g)\). Restricting these identities to the prefix shows that \(E_3\) on its **first six dirty rows** also has rank six: the restriction of \(GE_3\) has rank six, and it has zero entry at row seven and invertible diagonal scaling on rows one through six.

For any nine-clock opening, replace \(Z,XZ\) in the \(E_3\) basis by \(\delta_f=Z-f(X)\) and \(X\delta_f\); this just subtracts clock polynomials of degree at most three. The six dirty evaluations of these last two columns would be dependent if only one doubled label occurred: \(\delta_f\) vanishes on the singleton labels, so \(X\delta_f\) would equal that one clock times \(\delta_f\). There must be two different doubled labels among the six. In the stated star fork, (9) and the row-four test leave only row six for the remaining singleton within the prefix. If it is row six, rows four and five are necessarily two different doubled labels. It is also possible that the fourth singleton is after the clean stage; no such branch is excluded here.

## Exact guard and source pins

Run `python3 -B check.py | diff - exact-replay.log`. At each of the split primes 269 and 1997, the checker finds the five distinct roots of monic \(L_5\), computes \(\gamma=(\int_0^1 r_0)/(2r_0(a))\), then forms the remainder in (3). It checks both \(R_0\ne0\) and \(R_1+4R_0\ne0\) for every root. With \(Y=1+X\), reduction uses \(Y^2=4Y-2\), \(Y^3=14Y-8\), \(Y^4=48Y-28\), which makes the remainder test just two scalar expressions. The Gauss node is integral at either prime because the monic polynomial's coefficients have denominators prime to the residue characteristic; the tested denominators for its weight are units. Therefore both nonzero residues lift to nonzero numbers in \(\mathbb Q(a)\), and hence in any characteristic-zero coefficient field containing the clean node. No unknown stage clock, star gap or tableau coefficient is reduced modulo a prime.

The three previously verified inputs, including the rank hypothesis obtained from the row-ten proof, are pinned at the revision in `SOURCE-REVISION`; archive bindings are in `PINNED.tsv`.
