# A sharper triangular rank estimate from one more coefficient

At a rank jump \(j\to j+1\), compress only the first \(N\le j+1\)
divided powers, keeping the next power available for the residuals.
The key is that both residuals lie in the **same** space. On an
interval of constant rank, the dimensions already paid before the
interval limit the number of new rows that can use the old prefix.

**Local lemma.** Over a field let \(h_0,\ldots,h_{N-1}\) be a basis,
\(X\) diagonal, \(B\) lower triangular, and \(\dim W\le g\). Assume
\[
 h_{i+1}-Bh_i,\ (i+1)h_{i+1}-Xh_i\in W\qquad(0\le i<N)
\]
for some additional vector \(h_N\), not required to be independent,
and suppose every vector in \(W\) has zero first entry.
Use \(\epsilon=0\) for arbitrary lower triangular \(B\), or \(\epsilon=1\)
if strictly lower triangular. For \(k\ge1\), the following widths
force \(g\ge k\):
\[
 N\ge\begin{cases}
 (5k^2-k+2)/2 & \epsilon=0,\\
 (5k^2-3k)/2 & \epsilon=1,\ k\ge2,\\
 2 & \epsilon=1,\ k=1 .
 \end{cases}
\]
No restriction on the diagonal of a weak \(B\) or on the characteristic
is needed. Only \(N Bh_{N-1}-Xh_{N-1}\in W\) is used at the last index.
This argument uses one increasing family of row spaces for strict and
weak triangularity and works over the base field. The general local
thresholds and their compression wrapper are [checked in Lean](anchored-chronological-rank/REPLAY.md#anchor-and-the-common-residual-space).

**Work with rows only.** Write \(P_a\) for rows supported on the
first \(a\) coordinates, numbered from zero. Let \(T h_0=0\),
\(T h_i=h_{i-1}\) for \(1\le i<N\). Use the following row spaces:
\[
 R\coloneqq(W+\langle h_0\rangle)^\perp,\qquad C\coloneqq RB,\qquad E\coloneqq C\cap W^\perp.
\]
The two residual identities give
\[
 \mu BT=\mu\quad(\mu\in R),\qquad
 (\lambda X)T=(\lambda T)X-\lambda\quad(\lambda\in E).         \tag{A}
\]
Indeed the first identity follows on the basis, including \(h_0\).
For the second, write \(\lambda=\mu B\), so \(\lambda T=\mu\).
The two sides agree on \(h_i\) since
\((\lambda X)T h_i=i\lambda h_i\) and
\(\mu X h_i=(i+1)\lambda h_i\); at \(i=N-1\) the latter is exactly
the last residual combination tested by \(\mu\).

**The row flag.** Suppose \(g<k\), set \(r=k-\epsilon\), and assume
\(N\ge\epsilon\) since smaller widths are trivial. For
\(\epsilon\le a\le N\) define
\[
 L_a\coloneqq\{\lambda\in P_{a-\epsilon}:\lambda T\in P_a\},\qquad
 d_a=\dim L_a.
\]
Let \(f_a\) be the dimension of \(L_a\) modulo \(E\), that is, the
dimension of its image in the row space modulo \(E\). Likewise let
\(\eta_a\) be the dimension of \(P_{a-\epsilon}\) modulo \(C\).
Both are nondecreasing. We have
\[
 \dim(L_a\cap C)\ge a-g-1,\qquad \eta_a\le r,\qquad
 f_a\le g+\eta_a\le 2k-1-\epsilon=:M.                           \tag{B}
\]
Indeed \((R\cap P_a)B\subseteq L_a\cap C\) by triangularity and (A),
and this multiplication by \(B\) is injective by (A). This gives
the first two bounds. The last follows from \(\dim C-\dim E\le g\).
For a nonempty \(P_{a-\epsilon}\), also \(\eta_a\ge1\): the first
coordinate row annihilates \(W\), but cannot belong to \(E\)
by the second identity in (A) at its first coordinate.

**A constant rank forces an inclusion.** Suppose \(a\le c\) and
\(f_a=f_c\). Put \(S=L_c\cap P_{a-\epsilon}\). Then
\[
                         L_c\subseteq P_a+ST.                \tag{C}
\]
Indeed every \(\lambda\in L_c\) can be changed by an element of
\(L_a\) to lie in \(E\). For this representative, (A) gives
\(\lambda X\in L_c\). In particular both
\[
                  U=P_{a-\epsilon}+L_c,\qquad V=P_a+ST
\]
are invariant under \(X\): for \(V\) take \(\lambda\in S\); the
change preserves \(S\) and affects \(\lambda T\) only by a row in
\(P_a\), while \((\lambda T)X=(\lambda X)T+\lambda\in V\).

Any space invariant under a diagonal matrix is closed under projection
onto a single clock \(t\): multiply by \((X-zI)/(t-z)\) successively
over the other distinct clocks \(z\). Thus to prove \(U\subseteq V\)
it suffices to consider \(u\in U\) supported on one clock \(t\).
Write \(u=\lambda+y\), with \(\lambda\in L_c\cap E\) and
\(y\in P_{a-\epsilon}\). Then \(\lambda(X-tI)\in S\), hence
\[
        \lambda(X-tI)T=(\lambda T)(X-tI)-\lambda\in V.
\]
Projection to clock \(t\) gives minus the projection of \(\lambda\)
in \(V\), and the projection of \(y\) is already in \(P_a\).
This proves (C), without extending the field or separating repeated
coordinates.

**Cost of a constant rank.** Write \(s=\dim S\). The image of
\(ST\) modulo \(P_a\) has dimension \(s-d_a\), since the kernel
on \(S\) is precisely \(L_a\). From (C) and
\(\dim(L_c\cap P_a)\le s+\epsilon\), we get
\[
                        d_c-2s+d_a\le\epsilon.
\]
On the other hand the image of \(L_c\) modulo \(P_{a-\epsilon}\)
contains that of \(L_c\cap C\). By (B),
\[
 d_c-s\ge (c-g-1)-(a-\epsilon-\eta_a)\ge c-a-r+\eta_a.
\]

Finally \(S\subseteq L_a+E\), and both \(S\) and \(L_a\) are supported
on \(P_{a-\epsilon}\). Thus \(S\subseteq L_a+(P_{a-\epsilon}\cap C)\), giving
\[
 s-d_a\le\dim(P_{a-\epsilon}\cap C)-\dim(L_a\cap C)
      \le r-\eta_a .
\]

There is a second bound on \(s-d_a\) at every positive level. The
first coordinate row belongs to \(P_a\cap W^\perp\) but not to \(E\).
Consequently
\[
 \dim(S\cap E)+1\le\dim(P_a\cap W^\perp)
       \le\dim(P_a\cap R)+1\le\dim(L_a\cap C)+1.
\]
The middle inequality costs only the one test against \(h_0\);
the last uses the injection by \(B\) from (B). This is where using
the same \(W\) for both residuals matters. Since
\(L_a\subseteq S\subseteq L_a+E\), their images modulo \(E\)
coincide. Hence
\[
 s-d_a=\dim(S\cap E)-\dim(L_a\cap E)
      \le\dim(L_a\cap C)-\dim(L_a\cap E)\le f_a .
\]
Together these estimates give
\[
 c-a\le d_c-s+r-\eta_a\le s-d_a+\epsilon+r-\eta_a
      \le r-\eta_a+\epsilon+\min(r-\eta_a,f_a).                \tag{D}
\]

**Sum the ranks.** At level zero, \(L_c\subseteq E\) makes \(L_c\)
invariant under \(X\) by (A). Its projection to any single clock is
zero by (A) restricted to that clock, so \(L_c=0\) and (B) gives
\(c\le k\). This level occurs since \(L_\epsilon=0\).

At every positive level \(f_a=i\), (B) gives
\(\eta_a\ge t_i:=\max(1,i-k+1)\). Apply (D) to the first and last cuts
of each positive level. Each strict increase costs one coordinate;
there are at most \(M\) such increases. Including skipped levels at
their nonnegative upper costs gives
\[
 N\le k+M+\sum_{i=1}^{M}
     \bigl(r-t_i+\epsilon+\min(r-t_i,i)\bigr)
 =3k^2-(2+2\epsilon)k+1+\epsilon
   -\binom{\max(r-1,0)}{2}.
\]
Indeed \(\sum_i t_i=k-1+r(r+1)/2\); compared to charging
\(r-t_i\) twice, the saving is \(r-1-i\) for \(1\le i\le r-2\)
and zero otherwise. This gives the three thresholds above, including
\(k=1,\epsilon=1\) where the sum is empty and \(N\le1\).

The [preceding row-flag bound](https://github.com/dzhang314/RKResearch/blob/4032ce149c9374a0b35bc522ad273f4d8848a8d7/ai-generated/research/ANCHORED-CHRONOLOGICAL-RANK.md)
did not use this second estimate. The
[two-version audit](anchored-chronological-rank/REPLAY.md) checks
the local rank bound, not its two-ended RK stage-count application.

[Application to Runge–Kutta stage bounds](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends).

### How much can repeated clocks cost?

The minimum term in (D) can be dropped if each interval of constant
rank uses distinct clocks. More generally, only **disjoint pairs of
equal clocks** can contribute to its second charge. Write \(m_t\)
for the multiplicity of clock \(t\) among the \(N\) retained rows
*excluding row zero*. Under the same hypotheses, if \(g<k\), then
\[
 N\le \frac{3k^2+k}{2}-\epsilon+\sum_t\lfloor m_t/2\rfloor.    \tag{E}
\]
As before this is a written argument, with no assertion of Lean verification.

Consider a positive level with first and last cuts \(a,c\). Let
\(I=[a,c)\) and \(B_I=B[I,I]\). We claim
\[
 V|_I\subseteq\ker(\cdot B_I).
\]
Indeed \(P_aB\subseteq P_{a-\epsilon}\). For \(s'\in S\) choose
\(\nu\in L_a\) with \(s'-\nu\in E\). Since \(\lambda TB=\lambda\)
on \(C\) by (A), \(s'TB=s'-\nu+\nu TB\in P_{a-\epsilon}\).
Every row of \(V=P_a+ST\) is supported on \(P_c\), so the claim follows
by lower triangularity.

Fix a clock \(t\), and let \(F_t\) be the coordinate row space on its
fiber within \(I\). For \(u\in U\) supported on clock \(t\), take
the representative \(u=\lambda+y\) from (C), and set \(\mu=\lambda T\).
Both \(\lambda\) and \(\lambda(X-tI_N)T\) lie in \(V\), hence
\(\mu(X-tI_N)\in V\) by (A). Projecting onto every clock other
than \(t\) shows that the off-\(t\) part of \(\mu\) belongs to
\(V\). As \(\mu B=\lambda\), the preceding kernel claim gives
\[
 u|_I=(\mu_t|_I)B_I,
\]
where \(\mu_t\) is the projection onto clock \(t\).
Thus the \(t\)-part of \(U|_I\) is contained in both the kernel
and the image of the map \(F_t\to K^I,\ v\mapsto vB_I\).
Its dimension is at most \(\lfloor\dim F_t/2\rfloor\) by rank-nullity.
Here \(U\) and \(V\) are the clock-invariant spaces in (C); the argument
does not assume that \(B_I\) itself preserves clock fibers.

Consequently \(d_c-s\le\epsilon+\sum_t\lfloor\dim F_t/2\rfloor\):
restricting to \(I\) loses at most the skipped coordinate beyond \(S\).
Use this in the first inequality of (D).
The intervals of positive levels are disjoint, and none contains
row zero, so the pair counts sum to at most \(\sum_t\lfloor m_t/2\rfloor\).
The remaining budget is
\[
 k+M+\sum_{i=1}^M(r-t_i+\epsilon)
 =\frac{3k^2+k}{2}-\epsilon .
\]
This proves (E).

**Application to stage counts.** For the two-sided word bound, let
\(n_t\) be the multiplicity of an original stage clock \(t\) in the
field used for the proof (for a ring, the chosen residue field).
Reversing clocks preserves these multiplicities. The isolated virtual
coordinate is always the first retained row. Every other retained row
is physical, and on any one fiber the restricted columns \(h_i\)
belong to the span of \(h_0\) and \(W\) restricted there: use the clock
recursion and invert the positive integers below \(N\), units because
\(p!\) is a unit. The columns form a basis, so any retained fiber has
size at most \(1+g\le k\) under the contradiction hypothesis.

Thus the first eligible grade for each \(k\) may be lowered to the
minimum of the earlier threshold and
\[
 \frac{3k^2+k}{2}+1-\epsilon+
 \sum_t\min\{\lfloor n_t/2\rfloor,\lfloor k/2\rfloor\}.      \tag{F}
\]
The first thresholds at \(k=1\) are unchanged, as is \(d_2=6\) for ERK.
The same central dimension count and the same single rooted ERK surplus apply.
If the number of stages beyond first occurrences is \(o(p)\),
or just the number of *distinct values occurring more than once* is
\(o(\sqrt p)\), the summand total in (F) is \(o(p)\) uniformly for
\(k=O(\sqrt p)\). Summing the layers through
\(k\le\lfloor\sqrt{p/3}\rfloor\), with negative summands replaced by
zero, gives
\[
 \liminf_{p\to\infty}s/p^{3/2}\ge 2/(3\sqrt3).
\]
Indeed the positive-part sum differs from
\(\sum_{k\le\sqrt{p/3}}(p-3k^2)\) by at most \(o(p^{3/2})\).
For example, at order 256 with distinct physical clocks the resulting
lower bounds are 1,524 DIRK and 1,544 ERK stages from the linear tests,
or 1,545 ERK stages with full rooted order. These figures and the leading
coefficient above are conditional; the unconditional bounds are unchanged.
