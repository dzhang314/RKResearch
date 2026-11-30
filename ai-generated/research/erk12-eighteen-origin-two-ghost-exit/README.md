# The literal {1,2} two-zero chart with \(f_6=7\) is impossible for real ERK12

**Result.** A real strict explicit eighteen-stage tableau of ordinary
rooted order at least twelve cannot have precisely the two physical
zero output weights \(b_1=b_2=0\) and \(f_6=7\). The \(f_6=6\)
version of this placement is not excluded here. Nor are other
two-zero placements or tableaux with three or more zero weights.
The unrestricted real lower bound remains eighteen.

Use the
[two-ghost placement and rank theorem](../erk12-eighteen-two-ghost-placement/README.md).
In fact when \(f_6=7\) any width-eighteen tableau with exactly two
zeros one of which is the origin is forced into this \(\{1,2\}\)
placement. Thus this packet closes the full origin-plus-one-internal
case at \(f_6=7\). All applications below retain the literal
endpoints; no numerical monotonicity or distinctness of the
living clocks is assumed.

## 1. The genuine origin model makes the ghost-column square cheap

Grade is rooted size minus one. Set \(d=Ac-c^2/2\) and
\(h=2b(I-C)A-b(I-C)^2\). Our actual ranks give
\[
 d=d_2e_2\ne0,\quad
 F_5=\mathbb R e_2+wP_3(c),\quad
 F_6=\mathbb R e_2+wP_4(c)+\mathbb R\eta,\qquad
 \eta=e_1-L_6(c),
\]
where \(w=h/b\) on living rows, is zero on the two ghosts,
and \(L_6\) is the normalized shifted Legendre polynomial.
The head has at least eleven distinct living effective labels.
The actual \(e_1\in E_6\) has model \(L_6\) from its literal
origin read and its six ordinary moments, all zero since
\(b_1=0\). The actual \(e_{18}\in E_6\) has model
\(\beta XD\), where \(D=L_6'/42\) and \(\beta=42b_{18}\ne0\).
The true \(c_{18}=1\) gives \(\eta_{18}=-1\) while the
six-dimensional base above is terminal-zero. In particular
**every terminal-zero genuine grade-six pure is already in that
base**. The following actual marker holds at every living row
except 18:
\[
               F(c_i)=w_i q(c_i),\qquad \deg q\le4,\qquad
               F=\beta XD+(1-\beta)L_6 .                         \tag{1}
\]
Notice \(F(1)=1\).

The actual \(v=Ae_2\in F_3\) is nonzero at physical 3:
\(c_2\ne0\) (otherwise row 2 duplicates the origin), and
\(c_2v_3=c_3^2/2\) by the genuine \(d_3=0\).
If \(c_3=0\), both earlier coefficients in row 3 vanish
by this equation and its row sum, another origin duplicate.
Each rank or duplicate assertion refers to the original
physical rows, not those of a proposed shortened matrix.

The [three-quartic exit](../erk12-eighteen-sole-ghost-three-quartics/README.md)
therefore also excludes \(f_4=3\) here. Its actual inputs
\(c,c^2,c^3,U\) and the singular-repeat mask \((C/t-I)U\)
all have zero literal origin read. Consequently the formula
for each of its marked operations is unchanged when the
unweighted origin is omitted from its numerical \(A_{LL}\).
In particular the row-4 duplicate tests still use the actual
\(A_{41}\) from the original row sum, and its first two donor
rows are still physically 3 and 4. Its augmented determinant
confining all living clocks to three labels thus applies
without using a nonzero \(b_1\). Since clock comparison
gives \(F_4\) live projection inside \(wP_2\), and strict
growth gives \(f_4\le4\), we have
\(F_4=\mathbb R e_2+wP_2(c)\).

We use the following previously paid low-fit exit, stated
here with its full local input. If \(w=P(c)\) on all living
heads for a nonzero \(\deg P\le2\) (allowing a common rescaling),
then \(P\mid F\) by (1) at the at least eleven distinct head
labels. The \(P\)-weighted moments on living dormant rows
are exact through degree nine: subtract the true
\(b C^j w=0\), \(j\le9\), from the ordinary scalar moments.
There must be at least five distinct living dormant clocks,
including the true terminal. Otherwise the dormant hull
\(K\) of degree at most four gives \(PK\) orthogonal through
degree \(9-\deg K\). The small-degree Gram, or the unique
degree-six ordinary Legendre model when \(\deg K=4\), gives
a contradiction because \(K(1)=0\).
There are sixteen living stages, so the eleven head labels and
the five dormant labels are all singleton within their kinds.
For the actual living weighted reverse \(T\), the true
primitives on \(Y(P(1-Y)-w)\) and \(Y^2(P(1-Y)-w)\)
are exact on dormants: their head powers have degree at most
two, and their scalar powers degree at most four. These are
precisely the low reverse operations of the placement theorem,
not a reverse order hypothesis. The first two vanishing
primitives at the first nonzero reverse dormant \(a\) give
the scalar fit \(Y^2-6aY/5+3a^2/10\) up to scale. The next
masked primitive first reveals the reverse dormant clock \(3a/4\).
Both nonterminal dormant clocks vanish on the actual pencil
(1). The [exact degree-twelve minor gates](../erk12-eighteen-sole-ghost-seven-live-defect/README.md#3-the-exact-small-and-large-head-exits)
exclude a nonzero polynomial in the larger space
\(\langle L_6,D,XD\rangle\) having those two roots and
divisible by the calibrated quadratic. This proves the
low-fit exit without using \(w=d\) or a live physical origin.

The two genuine clock advances of \(F_3\) into \(F_5\) give
\(2\le f_3\le3\). If \(f_3=3\), its living projection is all
\(wP_1\), so \(w,Cw\) are genuine grade-three pures by the
actual \(e_2\) correction. Then \(w^2,Cw^2,C^2w^2\) are
genuine grade-six and terminal-zero. The base consequently
represents all three by \(wP_4\) on the living part.
Polynomial comparison of these successive shifts on the
eleven head labels fits \(w\) by degree at most two there.
The low-fit exit rules this out. There remains \(f_3=2\),
with the true
\[
           v=wR(c),\qquad \deg R\le1,\ R\ne0,\qquad
           v^2=wS(c),\qquad \deg S\le4 .                       \tag{2}
\]
The equality for \(v\) follows from its two paid shifts in
\(F_5\) and its zero ghost reads. Its square is terminal-zero
because \(v\in F_3\subset F_5\); thus it lies in the measured
base and its \(e_2\)-coordinate is also zero. This supplies (2)
without any extra-square elimination or a grade-six
terminal-zero hypothesis for the whole \(F_6\).

## 2. Exact degree bounds leave only a cubic or a fixed Radau quadratic

Let \(H\) be the monic hull of the \(N\ge11\) distinct
living head labels. At each such label record the actual
pools of \(bw,bw^2,bR(c)w^3\). Their numerators, over \(H'\),
are \(P_1,P_2,P_3\) with degree caps \(N-11,N-9,N-6\).
The first two follow from the \(wP_3\) lifts in \(F_5\)
and the paid marks through degrees nine and seven.
The third uses \(v(wp_2)(wq_2)\) of grade \(3+4+4=11\),
with \(p_2q_2\) spanning \(P_4\).
In particular \(P_1\ne0\): otherwise each of the at least
eleven effective labels would require two living head rows
to cancel its first pool among nonzero weights.
Equation (2) gives \(wR^2=S\) on head. Actual pooling on
the \(N\) labels and degree comparison give
\[
                   R^2P_2=SP_1,\qquad RP_3=SP_2               \tag{3}
\]
polynomially. In particular the \(P_3\) pool is genuinely
zero at an effective root of \(R\).

For clarity, if a uniform rational fit is \(w=P/Q\) on
the head with \((P,Q)=1\), its ordinary head weights are
\(QP_1/(P H')\). The exact residue transfer agrees with a
formal rule on \(Z(P)\) through degree
\(N+\deg P-2-\deg(QP_1)\), comparing the coefficient of
\(1/X\) in the partial fractions.
It also allows repeated or nonreal roots of \(P\):
their possible derivatives are killed by any full factor
\(P\). The local \(E_6\) rank from the placement packet
makes all nonzero heads at a uniform rational label
physically singleton, even if there is a dormant peer.
The living dormant clocks themselves are distinct from
one another for the same local reason, not by a global
hypothesis. Where \(P/Q\) fits uniformly, write \(m=\deg P\)
and \(M\) for the number of living dormant rows including
the terminal, so \(N+M=16\).

* **Constant \(R\).** Rescale to \(R=1\). Then \(w=P=S\)
  on all heads. By the low-fit exit \(m\ge3\), and (3)
  gives \(P_3=P^2P_1\), so \(N\ge2m+6\).
  If \(m=4\), \(N\ge14,\ M\le2\). The ordinary head
  residue exactness is at least eleven. The positive
  test
  \[
          (1-X)P(X)^2\prod_{\xi\ {\rm nonterminal\ dormant}}
                                 (X-\xi)^2                    \tag{4}
  \]
  has degree at most eleven and kills every actual dormant
  and formal head residue, a contradiction. If \(m=3\)
  then \(N\ge12,\ M\le4\); the same test excludes \(M\le3\).
  This gives \(N=12,M=4\), with a cubic \(P\) and
  \(v=P(c)\) on head up to the chosen cubic scaling.

* **Affine \(R=X-\rho\), \(S(\rho)\ne0\).**
  There is no effective head at \(\rho\).
  The fit is \(w=P/R^2\), \(P=S\), and (3) gives
  \(P_3=P^2P_1/R^3\), hence \(R^3\mid P_1\), \(N\ge14\).
  Thus \(M\le2\). The residue rule has degree at least
  \(m+7\), and (4) costs at most \(2m+3\le m+7\),
  contradiction for every \(m\le4\).

* **Affine \(R\), \(S=RP\) with \(P(\rho)\ne0\).**
  By (3) \(P_3=P^2P_1/R\), so \(R\mid P_1\), \(N\ge12\).
  If \(\rho\) were effective, the actual zero marked
  cubic pool gives \(R^2\mid P_1\) and the first and
  square pools at \(\rho\) are both zero.
  At most two living rows there can be head, with distinct
  nonzero \(w\) in the two-head case. Their first and
  square read matrix has full rank, so the individual
  weights could not both be nonzero. The one-head case
  also contradicts its first pool. Hence the pole is
  noneffective. The fit is \(w=P/R\), \(v=P(c)\)
  on head, and the residue rule is exact through \(m+8\).
  With \(M\le4\), (4) excludes \(m\le1\), and for
  \(m=2,3\) it excludes \(M\le3\), since its degree is
  \(2m+2M-1\). Thus \(N=12,\ M=4,\ m=2\) or 3,
  and \(P_1\) is a nonzero multiple of \(R\).

* **Affine \(R\), \(R^2\mid S\).** Write \(S=R^2P\),
  \(P\ne0,\ \deg P\le2\). The head fits \(P\) away
  from \(\rho\). The actual pure \(r=w^2-wP(c)\)
  is genuine through grade eight (use \(w\in F_4\))
  and is supported only at that possible exceptional
  clock. Both \(br=0\) and \(hr=0\) are genuinely
  paid, the latter by \(h\in L_2\).
  On mismatching nonzero-head peers these are the
  two sums with coefficients \(b_iw_i(w_i-P(\rho))\)
  and first marks \(w_i\). There are at most two such
  peers, with unequal amplitudes, so no mismatch is
  possible. Now the previous low-fit exit applies.

Test (4) is positive in integral over the real unit interval
and can vanish on any derivative residue of \(P\); it does not
require the actual clocks to lie in this interval. The factor
\(1-X\) kills the terminal read. This is the only way the
positivity argument is used; no coefficient sign is assumed.

## 3. The quadratic case is the fixed right-Radau factor

In the quadratic simple-pole case the ordinary scalar rule,
with a full formal quadratic \(P\) at the virtual nodes and
four living dormant rows, is exact through degree ten.
Let \(G_3\) be the monic hull of the three nonterminal living
dormant clocks. The polynomial \((1-X)P G_3\) vanishes
on the full rule, even if there had been a common root
or derivatives. Orthogonality through degree four
makes \(P G_3\) the fixed degree-five monic orthogonal
polynomial for \((1-X)dX\), up to scale.
Its reflected form for \(Y\,dY\) is proportional to
\[
                 J_5(Y)=462Y^5-1260Y^4+1260Y^3
                                  -560Y^2+105Y-6 .
\]
This has simple roots, with neither endpoint a root, by
the ordinary fixed Jacobi Gram (or the split-prime check
below). Therefore the first nonzero reverse dormant is
an actual omitted root \(a\) of \(J_5\), and the reflected
quadratic is a factor of \(J_5\) not vanishing at \(a\).
The actual first masked reverse primitive
\(Y(P(1-Y)-wR(1-Y))\) must have zero advance at that
dormant. Its pure subtraction through the true \(L_5\)
is allowed, because the head multiplier has degree at
most two; this would give \(J[Y P(1-Y)](a)=0\).

The companion exact split at the prime \(1489\) gives
the five roots \(196,419,1015,1163,1406\) in its residue
field. All thirty unordered quadratic-factor and omitted-root
tests have nonzero primitive numerators; with the primitive
values as stated their product is \(908\) modulo \(1489\).
The product over all these choices is a symmetric rational
polynomial in the five roots with all denominators units
at the test prime; thus a nonzero residue precludes any
characteristic-zero vanishing factor. This closes the
quadratic chart, including all previously possible dormant
clock coincidences.

## 4. The cubic symmetric gate still pays the zero-weight origin

Both surviving cubic pole choices have \(N=12\) singleton
head labels and four distinct living dormant rows; the head
residue rule is exact through degree eleven.
Let \(G_3\) again be the three nonterminal living dormant
hull. No root of \(P\) is a living dormant clock.
If one were shared, remove that copy from
\((X-1)P G_3\), retaining the full factor \(P\) needed
for formal derivatives and retaining all living dormant
zeros. This degree-six polynomial has the terminal root
and is orthogonal through degree five, impossible for
the fixed ordinary Legendre \(L_6\).
By comparison of (1) and the uniform head fit, \(P\mid F\):
in the affine case one gets \(RF=Pq\) and uses
\((P,R)=1\); the constant case is immediate.
Since \(G_3\mid F\) at the actual dormants, \(F\) has
degree six and is proportional to \(PG_3\).

If \(\beta=1\), then \(F=XD\), so \(P G_3\) has only
the one zero at 0 and the five simple fixed \(D\)-roots.
If \(0\) is in the fitted factor \(P\), use the
unmarked true contrast \(P(c)-v\): its physical origin
read is already zero. Otherwise the zero belongs to
a living dormant and is removed by the first clock
mark \(X(P(c)-v)\). Clear the actual physical row 2
by \(e_2\) in either input. The first genuinely nonzero
living dormant read is at an omitted fixed \(D\)-root;
there the real \(F_4,F_5\) vanish, so strictness
would make \(J[P]\) or \(J[XP]\) zero there.
In the first case \(P=XP_0\) with \(P_0\mid D\);
in the second \(P\mid D\). Both are the already
checked [fixed omitted-factor test](../erk12-eighteen-aligned-endpoint-fit/README.md).
Thus \(\beta\ne1\), and \(F(0)=1-\beta\ne0\).
In particular there is no dormant at numerical clock
0 among the **living** four and \(P(0)\ne0\).

We now insert the physical origin as the fifth dormant
site with weight zero, not as a living site and not as
a fictitious nonzero scalar weight. Write \(x=(0,u,m,z,1)\)
for the five actual dormant clocks, in physical order,
and \(p_i=b_iP(x_i)\), so the first entry of \(p\) is zero.
Here the letters \(u,m,z\) only name the three physical
nonterminal living clocks. Let \(f=P(c)-v\) with its
physical row 2 cleared by \(e_2\), choosing the genuine
cubic \(v\) normalized to the head fit. The input \(f\)
is supported on these five physical rows and equals \(P\)
there. Its physical origin read is \(P(0)\), which
is **not** silently subtracted. Define the strictly lower
five-by-five matrix on these actual sites by
\[
                         N_{ij}=p_i A_{ij}P(x_j).
\]
At each living dormant the forward \(A f,A(Cf)\) are
the exact scalar primitives of \(P,XP\) because the
actual grade-four and grade-five pures are zero there.
The corresponding true reverse operations \(T\) on
living rows also integrate \(P,XP\) exactly at dormants,
paid through \(L_5\). This yields the usual row and
transpose identities on the living entries for
\(N1,Nx,N^{\mathsf T}1,N^{\mathsf T}x\), with the actual
origin included as a forward donor.

The two potentially missing transpose identities at the
unweighted origin are indeed zero. They follow from the
**actual original grade-six pair** \(e_1\) with model \(L_6\).
The genuine \(Ae_1\) has model \(J L_6\), and
\[
        b(f\odot Ae_1)=\int_0^1 P\,JL_6=0,\qquad
        b(Cf\odot Ae_1)=\int_0^1 XP\,JL_6=0 .                 \tag{5}
\]
Their true grades cost \(3+7=10\) and \(4+7=11\).
Integration by parts transfers the primitives to
\(J_R P,J_R(XP)\), of degrees four and five, so the
right sides are zero by ordinary \(L_6\) orthogonality.
Multiplying each by \(P(0)\) makes it exactly the
original origin component of \(N^{\mathsf T}1\) or
\(N^{\mathsf T}x\). The forward identities at the
origin hold by strictness and its zero \(p\)-entry.
Both zero-weight physical rows are therefore accounted
for separately in this true five-site matrix.

It follows that \(S_*=N+N^{\mathsf T}-p p^{\mathsf T}\)
annihilates \(1,x\), with diagonal \(-p_i^2\) by strictness.
The ordinary paid product of the grade-five input
\(C^2 f\) and its grade-six advance gives
\((x^2)^{\mathsf T} S_* x^2=0\). The terminal leakage of
\(F_6\) is not removed: this is a global paid product,
not a rowwise grade-six primitive assertion.
For the hull \(H_5=\prod_i(X-x_i)\), the annihilator
of \(1,x\) is spanned by the three barycentric
vectors \(x^j/H_5'(x)\), \(0\le j\le2\).
Express \(S_*\) as the corresponding symmetric
bivariate polynomial kernel. The quadratic-by-quadratic
read eliminates the coefficient \(X^2Y^2\), so its
diagonal polynomial has degree at most three.
Barycentric comparison of the five diagonal values
gives \(\sum_i p_i^2 H_5'(x_i)=0\), including the zero
first summand. The exact dormant \(P\)-weighted rule
(through degree eight, from the genuine \(f\)) applied
twice to the divided difference then gives
\[
          \iint_{[0,1]^2} P(X)P(Y)
             \frac{H_5(X)-H_5(Y)}{X-Y}\,dX\,dY=0.             \tag{6}
\]

The two first actual masked tests are also unchanged:
\(Cf\) is zero at all predecessors of \(u\), and its
forward advance is exact there; on the living weighted
reverse the analogous \((1-X)f\) pays the primitive
exact at \(z\). Thus \(J[XP](u)=0\) and
\(J_R[(1-X)P](z)=0\). The hull factors \(F\propto PG_3\)
and \(H_5=X(X-1)G_3\) have the same dimensions as in
the
[exact cubic projection theorem](../erk12-eighteen-sole-ghost-cubic-exit/README.md#2-the-physical-legendre-pencil-and-a-linear-symmetric-row).
Indeed \(F\) belongs to the permitted full Legendre pencil
and its \(L_6\) coefficient \(1-\beta\) is nonzero;
hence \(D(u)D(z)\ne0\). The already replayed scalar
elimination uses only these polynomial facts, the
two first primitives and (6). It is valid for these
five sites although one \(p_i=0\), because the weighted
matrix was rebuilt in (5) to pay exactly the same
scalar gate. Its guarded characteristic-zero resultants
contradict the cubic chart. This completes the
\(\{1,2\},f_6=7\) exclusion.

## Verification and dependencies

The new scalar arithmetic is just the right-Radau check
in section 3. The exact Python replay and the standalone
module-style Lean check compute its orthogonal row,
complete split, denominators and thirty tests. The
large cubic resultants and the earlier finite gates are
used by explicit scope transfer; they are not duplicated.
The RK reasoning remains a written proof, not a native
Lean theorem. Neither the input to the reverse matrix
nor any full-rank statement assumes that two distinct
physical rows have distinct numerical clocks. The
distinct dormants and singleton heads are proved at the
points at which they are used.
