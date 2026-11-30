# One shared old copy does not repair the live distinct 9+11 fold

This note treats the actual three-copy nine-old fold with eleven
pairwise distinct, nonzero-weight late sites, exactly one of them
shared with an old integrated copy. The shared slot is not last in
reverse chronology. The boundary case with the shared slot last is
an earlier clone deletion, not this calculation. We do not infer
an unrestricted width bound, and do not conjugate through zero
weights.

Use the literal degree-five decoder, reflected cubic old hull \(B\),
actual \(Z_7,Z_8\) hypotheses, and true scalar primitive defects
\(D_j=N^\top(bX^j)-bJX^j\) of the
[chronological cap](../dirk14-nine-old-chronological-projection-cap/README.md).
In particular assume full real scalar degree-thirteen exactness,
and ordinary order fourteen for the claimed lower-side implication.
Let \(e_\kappa\) be the single shared-position covector. Causality and
the last unshared reverse slot give \(\dim W_8\le4\).
Through grade thirteen the scalar bushes give
\(BP_{m-4}\subset Z_m\) for \(8\le m\le13\): successively adjoin
each degree-\((m-1)\) scalar bush, since its degree-five decoded
part shares the three old evaluations. In this note
\(W_m=Z_m^\perp\) and \(Jf(X)=\int_0^X f\).

## Raw low defects

Let \(K_i=1/[B(X_i)L'(X_i)]\) off \(\kappa\), with \(L\) the monic
hull of those ten distinct clocks. Off \(\kappa\) any member of
\(W_m\), \(8\le m\le13\), is \(Kp\) with
\(p\in P_{12-m}\), where negative degree means the zero space.
This is the cardinal leading-coefficient identity and the
Vandermonde dimension on those ten sites. The shared clock
vanishes in every tested \(BP_{m-4}\).

Thus \(D_0\in W_{13}\) is local, and \(D_1\in W_{12}\) is local too:
any nonzero off part of the latter gives five independent clock
pads in \(W_8\). If \(D_0\) or \(D_1\) is nonzero, \(e_\kappa\)
belongs to \(W_{12}\), hence \(W_8\). Then \(W_{11}\) is local,
since any nonzero off part there gives four independent clock
pads, exclusive of the local one. By unary closure
\(N^\top e_\kappa\in W_{11}\) is local. Delete this coordinate
in the raw transpose quotient. All \(D_0,D_1,D_2\) vanish on the
quotient. At the first nonzero entry of the retained weighted \(X\)
input, the exact \(X,X^2\) equations require respectively diagonal
\(X/2\) and \(X/3\), impossible. Such an entry exists by distinctness
and nonzero weights. Therefore \(D_0=D_1=0\), and the same diagonal
argument guarantees \(D_2\ne0\).

If \(D_2\) is diffuse, its four pads already exhaust \(W_8\).
It has at least nine nonzero off coordinates. Cancelling there
in each clock-padded equality gives the same actual \(T_j,R_j\)
degree bounds as in the disjoint corollary. On this live chart
diagonal conjugation is legitimate. The
[fifth-contact proof](../dirk14-nine-old-chronological-projection-cap/fifth-contact.md)
now applies without requiring the shared root to be disjoint:
its local argument uses distinct late clocks, and its scalar
positive tests vanish on this root as well as on all old sites
since they use \(B^2\). This leaves only the attempted local
repair \(D_2\in\mathbb R e_\kappa\).

## Literal local second defect and its actual exported column

Write \(\widehat A=\operatorname{diag}(b)^{-1}N^\top
\operatorname{diag}(b)\). From \(D_0=D_1=0\) its first clock
is \(0\). Its first proper clock is necessarily the shared \(r=X_\kappa\):
on origin plus first proper, exact \(1,X\) force diagonal \(r/2\),
giving actual second defect \(r^3/6\ne0\). Let \(u\) be the next
proper clock, distinct from \(0,r\). At the \(u\) row exact
\(1,X,X^2\) uniquely set the three taps on \(0,r,u\). In particular
the \(r\) tap is
\[
                         a_{u,r}=\frac{u^3}{6r(u-r)}\ne0 .
\]
Define \(G_\kappa=0\) and \(G_i=\widehat A_{i,\kappa}\) off
\(\kappa\); the raw weighted vector \(bG\) is in \(W_{10}\) since
\(N^\top e_\kappa\in W_{10}\) and \(e_\kappa\in W_{11}\).
Its off-part is nonzero by the \(u\) tap. The pads of \(bG\)
give exactly three independent off directions, hence
\(W_8=\langle e_\kappa,bG,bXG,bX^2G\rangle\).
The off part of \(bG\) has at least eight nonzero coordinates
because its cardinal numerator has degree at most two. For
each \(m=8,9,10\), membership in \(W_m\) implies that its off
ratio over \(bG\) is a polynomial of degree at most \(10-m\):
write the ratio in \(P_2\) using \(W_8\), pad by \(X^{m-8}\),
and compare the two polynomials at the at least eight
nonzero coordinates. The same representations also account for
their zero coordinates, including the origin.

Consequently, on rows outside \(\kappa\), the actual outputs satisfy
\[
 \widehat A X^j=JX^j+G\, t_j(X)\quad(0\le j\le5),\qquad
 \widehat A(X^q G)=G\, S_q(X)\quad(q=0,1),
\]
where \(t_0=t_1=t_2=0\), \(\deg t_j\le j-3\) for \(j=3,4,5\),
and \(\deg S_q\le q+1\).
These are literal grade statements: use \(D_j\in W_{13-j}\);
for the marked inputs use \(X^q bG\in W_{10-q}\) and the actual
unary inclusion \(N^\top W_{10-q}\subset W_{9-q}\).
Here all full marked inputs \(G,XG\) have zero in slot \(\kappa\).
The actual cubic defect at \(u\) is \(u^3(u-2r)/12\);
dividing by the nonzero \(a_{u,r}\) gives
\[
                              t_3=\frac{r(u-r)(u-2r)}{2}.
\]
In particular \(u=2r\) merely sets \(t_3=0\); it does not
kill the exported column or remove this branch.

## Causal deflation and the strict core

Remove slot \(\kappa\), calling the retained principal matrix \(A_C\).
The first two retained clocks are \(0,u\). Use the rank-one
restoration
\[
 \widetilde A=A_C+G\ell,\qquad
          \ell(f)=\left(1-\frac r u\right)f(0)+\frac r u f(u).
\]
Here \(f(0),f(u)\) literally select the first two retained
coordinates, not abstract interpolation through future samples.
\(G\) is zero on the retained origin by triangularity, and at
every other retained row the \(u\) coordinate is already available,
possibly as self. Thus \(\widetilde A\) is lower triangular.
For a scalar monomial the principal restriction removed exactly
\(G r^j\), while the transfer adds \(G\ell(X^j)\). For the
marked vectors it removes zero and adds \(G\ell(X^q G)\).
Hence, keeping the *same literal primitive* \(J\),
\[
\begin{aligned}
 \widetilde A X^j&=JX^j+\widetilde h\,\widetilde T_j(X),&
 &\widetilde h=r(u-r)G,\ j=0,\ldots,5,\\
 \widetilde T_0&=\widetilde T_1=0,&
 &\widetilde T_2=1,\quad \widetilde T_3=3u/2,\\
 \widetilde A(X^q\widetilde h)
   &=\widetilde h\,\widetilde R_q(X),&&q=0,1 .
\end{aligned}
\]
Explicitly \(\widetilde T_j=[t_j-r^j+\ell(X^j)]/[r(u-r)]\).
Using \(\ell(X^j)=r u^{j-1}\) for \(j\ge1\)
gives \(\widetilde T_2,\widetilde T_3\) above even at \(u=2r\).
The degree bounds are one and two for \(\widetilde T_4,\widetilde T_5\)
and \(q+1\) for \(\widetilde R_q=S_q+\ell(X^qG)\).
This deflation is just a tool on the actual low action, not a
claim of tableau equivalence or scalar quadrature after deletion.

These are exactly the hypotheses of the
[strict ordinary core](../dirk14-nine-old-local-second-all-delays/core.md),
including its separate singular-pivot arguments. The fourth
retained proper clock is impossible, but the retained block
has nine distinct proper clocks. This excludes the one-shared
local repair under the stated nonzero-weight architecture.

Run the following local arithmetic replay with SymPy. For the
dependent chronological and strict-core exclusions use the
replays in their own packets.

~~~sh
python replay.py | diff - replay.txt
sha256sum -c SHA256SUMS
~~~
