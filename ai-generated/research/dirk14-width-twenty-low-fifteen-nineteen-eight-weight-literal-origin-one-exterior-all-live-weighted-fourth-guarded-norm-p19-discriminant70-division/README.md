# Source-only discriminant-power removal from the guarded structural norm

**Unrun.** Use the same real DIRK14 earlier-ghost,
first-weighted-fourth width-twenty chart as the
[structural norm](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division/README.md):
seven-pair ranks \((12,15,19,20)\), eight ordinary
nonzero weights, literal weighted origin, one ordinarily
weighted exterior singleton, noninvariant \(F_6^0\),
three live early proper heads, and all five ghosts
before the third proper raw. The argument below is
first a **characteristic-zero polynomial identity**.
Its separate implication for characteristic-19
parameter residues is given after the identity.

Use the exact **original-diagonal** \(D\) cubics \(M,F_u\)
and their padded degree-\((3,3)\) resultant \(R\)
in equations (1)–(5) of the
[two-cubic source](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight/README.md).
There is no normalized diagonal replacement in these
formulas. The original sharper divisor of the
[structural packet](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division/README.md) is
\[
 B_\sharp \coloneqq
 r^{12}(r-u)^4(r-a)^2(r-b)^2(u-a)^2(u-b)^2u .
\tag{1}
\]
Its sequel is the exact divisibility
\[
 B_\star \coloneqq B_\sharp(r-u)^3(r-a)^2(r-b)^2
 \ \mid\ R .
\tag{2}
\]
In particular the raw exponents at \(r=u\) and
\(r=a,r=b\) are at least 7 and 4 respectively. We do not
need exact valuations, and we do not claim any
additional factor at the other collisions.

## 1. The blow-up at a fourth-clock collision

Let \(s\) denote whichever earlier label collides with \(r\),
and let \(x,y\) be the other two earlier labels. For this
calculation \(s,x,y\) are independent indeterminates.
Write \(r=s+\epsilon,\ D=\epsilon z\) and work over
\(\mathbb Q(s,x,y)[[\epsilon]]\). For the previously
defined \(P_i,E_i,S_i,V_i,L_i,B_i^*\), set
\(Z_i=rP_i-DE_i\), so
\[
       S_i=(r-i)Z_i-D rP_i,\qquad
       V_i=L_i Z_i+D rP_i B_i^* .
\tag{3}
\]
This uses the stated original sign of the two terms.

Put \(A_x=s(s-y), A_y=s(s-x)\), and
\(H_s=s(s-x)(s-y)\) for this calculation. For
\(i=x\), \(P_i=\epsilon(r-y)\) and
\(\left.E_i\right|_{\epsilon=0}=2s(s-y)\). Thus
\(Z_x/\epsilon\) reduces to \(A_x(1-2z)\) while
\(D rP_x\) has order at least two. The same holds
with \(x,y\) exchanged. At \(s\),
\(Z_s\) reduces to \(H_s\), \(L_s\) reduces to \(H_s\),
and \(S_s/\epsilon\) reduces to \(H_s(1-z)\).
Consequently
\[
\begin{array}{ll}
 S_i/\epsilon \ \longmapsto\ (s-i)A_i(1-2z),&
 V_i/\epsilon \ \longmapsto\ L_i^0 A_i(1-2z)
                                      \quad(i=x,y),\\
 S_s/\epsilon \ \longmapsto\ H_s(1-z),&
 V_s \ \longmapsto\ H_s^2 ,
\end{array}
\tag{4}
\]
where \(L_i^0\) is \(L_i\) specialized at \(r=s\).
In particular \(M(\epsilon z)=\epsilon^2\widetilde M(z)\).
Its specialization is
\[
 \widetilde M_0(z)=C_M(1-2z)^2,\qquad
 C_M=A_x A_y H_s^2
       [x(s-x)L_y^0+y(s-y)L_x^0].
\tag{5}
\]
The summand of \(M\) selected by \(s\) has one extra
\(\epsilon\) and does not contribute to (5).

Here \(C_M\) is genuinely nonzero in the generic field.
In fact \(\tau'(x)=(x-y)(x-s)\) and
\(\tau''(x)=2[(x-y)+(x-s)]\) give
\(L_x^0=(x-s)[(5x-2s)(x-y)+2x(x-s)]\); exchange
\(x,y\) for the other expression. The bracket in (5)
is
\[
 -(x-s)(y-s)[2s(y-x)^2+2xy(x+y-2s)] .
\tag{6}
\]
For example, the latter bracket is nonzero after
setting \(x=0\) with \(s,y\) still generic.
This is a polynomial nonvanishing check only, not
a substitution of a zero clock into a physical role.

## 2. The two F limits, including the cubic and quadratic coefficients

Write \(\ell=1\) if \(s\ne u\), and \(\ell=2\)
if \(s=u\). We have
\(F_u(\epsilon z)=\epsilon^\ell\widetilde F(z)\).
In both cases the specialization of \(\widetilde F\)
is nonzero affine with its single root at \(z=1/2\).

**Collision with an unordered earlier label, \(s\ne u\).**
The first term of \(F_u\) is
\(r S_u(D)\widehat\Delta(D)(D+u-r)\).
By (4), after dividing by \(\epsilon\) its limit
is a constant times \(1-2z\). The constant is nonzero:
apart from the moment determinant, its factors are
\(s,(s-u),A_u,s,(u-s)\), each nonzero in the
generic field. The moment determinant
\(\widehat\Gamma\) at \(r=s\) is not identically
zero, since for \(s=r=1\), \(x,y\) distinct negative,
the weight \(t\tau(t)\) is of one strict sign on
\(0<t<1\), and its two-moment Gram determinant
is strictly positive by strict Cauchy–Schwarz.
The other two terms of \(F_u\) carry \(D^2\)
and do not contribute to the limit after division
by \(\epsilon\).

**Collision with the selected label, \(s=u\).**
Put \(G_2(t)=t(st-x)(st-y)\), and
\[
 A'_j \coloneqq \int_0^1 t^j(t-1)G_2(t)\,dt,\qquad
 H \coloneqq A'_0 A'_2-(A'_1)^2 .
\tag{7}
\]
At \(r=s\) one has
\(\widehat A_j=s A'_j\),
\(\widehat\Gamma=s^2 H\), and
\(\widehat S_c=sH\). The last equality follows
by evaluating the two terms of \(\widehat\ell\)
against \((t-1)G_2\):
\(s[(A'_2-A'_1)A'_0-(A'_1-A'_0)A'_1]=sH\).
Also \(\widehat\Delta\) reduces to \(s^3H\),
\(\tau'(u)=(s-x)(s-y)=P_s^0\), and the first
term gains \(D+u-r=\epsilon(z-1)\). The second
term of \(F_u\) has order at least four, from
\(D^2,\tau(r),S_u\). The first and third terms
have the same constant \(s^5P_s^0 H\). Consequently
\[
 \widetilde F_0(z)=s^5P_s^0 H
             [(1-z)(z-1)+z^2]
           =s^5P_s^0 H(2z-1).
\tag{8}
\]
Again \(H\ne0\) in the generic field, by the
one-sign Gram determinant at \(s=1,\ x,y<0\)
distinct, this time for \((t-1)G_2\).

For the infinity calculation also track the highest
coefficients of the two rescaled cubics.
In \(F\), the coefficient of \(D^3\) is divisible
by \(\tau(r)\): in its first term the coefficient
of \(D\) in \(\widehat\Delta\) has that factor,
the whole second term has it already, and the
last term has degree at most two. Thus that
coefficient has order at least one in \(\epsilon\).
It follows that the coefficient of \(z^3\) in
\(\widetilde F\) has order at least \(4-\ell\),
at least two in both cases. The coefficient of
\(z^2\) has order at least one: for \(\ell=1\) this
follows directly by scaling, and for \(\ell=2\)
it follows from the cancellation in the affine
limit (8). These coefficient orders are needed
even though some forms lose degree at specialization.

## 3. Disjoint linear factors and the padded resultant

Work with the binary cubics of \(\widetilde M,\widetilde F\)
in \((d_0,d_1)\), with \(z=d_1/d_0\).
The simple finite root of \(\widetilde F_0\)
lifts over \(\mathbb Q(s,x,y)[[\epsilon]]\)
to \(z_f=1/2+O(\epsilon)\).
The corresponding primitive linear factor is
\(L_f=d_1-z_f d_0\) and
\(\widetilde F=L_f F_2\) as homogenized forms,
\(F_2\) of padded degree two.
For \(i=x,y\), (4) now gives
\(S_i,V_i=O(\epsilon^2)\) at \(z_f\).
The \(x,y\) summands of \(M\) are then
\(O(\epsilon^4)\) and its \(s\)-summand
\(O(\epsilon^5)\). In particular
\(\widetilde M(1,z_f)=O(\epsilon^2)\).

At the other projective point use \(v=d_0/d_1\).
The reduction of \(\widetilde M(v,1)\) from
(5) is \(C_M v(v-2)^2\), giving a simple root
at infinity \(v=0\). It lifts to \(v_m=O(\epsilon)\).
Its primitive linear factor is \(L_m=d_0-v_m d_1\)
and \(\widetilde M=L_m M_2\) with \(M_2\)
of padded degree two. The preceding coefficient
orders show
\(\widetilde F(v_m,1)=O(\epsilon^2)\):
the cubic coefficient has that order, the
quadratic coefficient is multiplied by \(v_m\),
and the last two terms contain \(v_m^2,v_m^3\).
As \(L_f(v_m,1)=1-z_f v_m\) is a unit, also
\(F_2(v_m,1)=O(\epsilon^2)\).

The finite and infinite factors are disjoint
modulo \(\epsilon\); in particular their linear
resultant is a unit. Factoring them by monic
division in the two affine coordinate charts
and rehomogenizing has introduced no denominators.
By multiplicativity of the homogeneous resultant,
\(\operatorname{Res}_{3,3}(\widetilde M,\widetilde F)\)
contains the factors
\(\operatorname{Res}_{3,1}(\widetilde M,L_f)\)
and \(\operatorname{Res}_{1,2}(L_m,F_2)\).
Up to signs these are the two evaluations with
order at least two just proved. The remaining
factor \(\operatorname{Res}_{2,2}(M_2,F_2)\)
is integral in the power-series ring. Thus the
rescaled padded resultant has order at least four.
This argument does not double-count a single
projective point and does not require full
degree after specialization.

The original diagonal substitution \(D=\epsilon z\)
contributes \(\epsilon^9\) to the padded cubic
resultant. Indeed its Sylvester monomials have
weight 9 in the coefficient weights \(j\) of
\(D^j\). Pulling out the two form factors
\(\epsilon^2,\epsilon^\ell\) contributes
\(\epsilon^{3(2+\ell)}\) by bihomogeneity.
Hence
\[
 \epsilon^9 R=\epsilon^{3(2+\ell)}
          \operatorname{Res}_{3,3}(\widetilde M,\widetilde F).
\tag{9}
\]
For \(\ell=1\) this gives order at least four in
\(R\); for \(\ell=2\) it gives at least seven.
In each case order was proved over the rational
function field in the remaining independent variables,
so the lower coefficients in its \(\epsilon\)-expansion
vanish as polynomials. Undo the substitution
\(r=s+\epsilon\) to get divisibility by the appropriate
linear factor \(r-s\) in \(\mathbb Q[r,u,a,b]\).

## 4. Exact exponent ledger and global symmetric factor

The existing factors and the stronger powers proved
here are as follows. Listed exponents are lower bounds
on the raw resultant; zero means **not asserted**,
not a claim of a generic value.

| Role collision | Power in \(B_\sharp\) | Proved lower power in \(R\) | Extra power used |
| --- | ---: | ---: | ---: |
| \(r=u\) | 4 | 7 | 3 |
| \(r=a\) or \(r=b\) | 2 | 4 | 2 |
| \(u=a\) or \(u=b\) | 2 | 2 | 0 |
| \(a=b\) | 0 | 0 | 0 |

The already-proved unary factors \(r^{12}u\)
in (1) are neither changed nor used to earn
any of these collisions. The pairwise-difference
linear polynomials, and those unary factors, are
irreducible and pairwise nonassociated up to
orientation sign. Thus the relevant powers multiply
in \(\mathbb Q[r,u,a,b]\). They are monic in a role
variable up to sign. Repeated monic division by these
polynomial factors shows \(R/B_\star\) still has
coefficients in \(S=\mathbb Z[1/(420\cdot6435)]\);
the generic power-series witnesses added no coefficient
denominators. This proves (2) as an exact
polynomial divisibility.

For a fixed unordered pair of distinct hull root indices,
the entire 420-role count is:

| Placements of the two indices | Roles | Extra exponent per role |
| --- | ---: | ---: |
| Distinguished \(r,u\) | 20 | 3 |
| \(r\) and one unselected earlier label | 40 | 2 |
| \(u\) and one unselected earlier label | 40 | 0 |
| Both unselected earlier labels | 20 | 0 |
| One selected, one omitted | 240 | 0 |
| Both omitted | 60 | 0 |

For example, the directed \(r,u\) pair leaves
\(\binom52=10\) choices for the unselected pair.
A directed \(r\), unselected-pair-member choice
leaves 5 choices for \(u\) and then 4 for its
other unselected member. The opposite directions
have the same counts. Thus the first row gives
directed powers 30, the second gives directed
powers 40, and reversing the differences gives
no sign because both powers are even. For each
unordered root pair the extra gap power is 140.
With \(\mathcal D(T)=\operatorname{disc}_X
 W_T^{\rm mon}(X)=\prod_{\alpha<\beta}
(\rho_\alpha-\rho_\beta)^2\) in the **same monic-hull**
convention as (1), the exact identity in \(S[T]\) is
\[
 \mathcal N_\sharp(T)=\mathcal D(T)^{70}\mathcal N_\star(T),
 \qquad
 \mathcal N_\star(T)\coloneqq
       \prod_{\text{420 roles}}(R/B_\star).
\tag{10}
\]
All quotients are polynomial and the products symmetric,
so the equality is before any reduction at 19. The new
separate degree bounds \(33,17,21,21\) and the same single
far-root count also give degree at most \(60(33+17)+120(21)=5520\).
The full degrees of \(\mathcal N_\sharp,\mathcal D\)
are 6360 and 12, so degree 5520 is exact. Their leading
coefficients are 19-units (verified structural packet),
hence the exact identity makes the leading coefficient
of \(\mathcal N_\star\) a 19-unit as well.

## 5. Analytic cancellation and the separate residue implication

For any genuine real tableau under the stated chart
hypotheses the seven proper hull roots are distinct
and nonzero; the four chosen actual clocks have
all these paid differences. At the actual parameter,
\(R=0\) and \(B_\star\ne0\) for the actual role,
so \(\mathcal N_\star(\theta)=0\).
Equivalently \(\mathcal D(\theta)\ne0\)
permits the exact characteristic-zero cancellation
in (10). This conclusion does **not** require
\(\mathcal D(\bar\theta)\ne0\) beforehand.
It is not a removal of a factor because a reduced
guard vanishes, nor an assumption of a good residue.

Separately, the
[verified residue census](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-residue-degree-census/OUTCOME.md)
counts exactly two coalescent-only irreducibles,
degrees 2 and 10 and multiplicity 70 each.
Their distinct degrees sum to 12, so they account
for the entire degree-12 reduced discriminant,
each of multiplicity one in \(\overline{\mathcal D}\).
Thus reducing the **already proved** (10) removes
all 840 coalescent weighted mass, and
\(\overline{\mathcal N}_\star\) is coprime to
\(\overline{\mathcal D}\). Only now conclude
that an actual parameter cannot reduce into such
a collision at a place over 19: a root of the
monic normalization of \(\mathcal N_\star\)
is integral there and must reduce to a root of
its reduction. The unit-leading fact matters:
a nonunit leader would not give this integrality
or preserve polynomial degree under reduction.

The [separate simple-good CRT screen](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-crt-phase-b-screen-receipt/README.md)
does not overlap the discriminant factors.
Together they leave residue mass 732
(\(1572-70\cdot12\)) in this chart. This
calculation does not change the zero-clock factor
\(C_0\) or any repeated-good factor with a
reduced diagonal guard zero; both require other
arguments. It makes no assertion that a surviving
residue lifts to characteristic zero or that
the real chart is closed. In particular, a
factorization of the residue polynomial is not
a factorization of the necessary polynomial over
\(\mathbb Q\). An actual algebraic parameter's
monic minimal polynomial over \(\mathbb Q\), and
the monic quotient dividing a monic necessary
polynomial, are 19-integral by integrality of
their roots and integrally closedness of
\(\mathbb Z_{(19)}\). Their degrees stay fixed
modulo 19. To infer a bound from the residual
mass, one must additionally use the all-place
scope: every irreducible factor of the reduced
minimal polynomial is realized at a place, by
lying over from \(\mathbb Z_{(19)}[\theta]\)
to the integral closure. Then its factor
degrees count with multiplicity, including
ramification, not as a list of characteristic-zero
irreducibles. Neither this residue argument nor the analytic
cancellation proves a stronger unrestricted stage bound.

## 6. Bounded independent arithmetic check

Use the literal degree-6360 coefficient array of the
structural quotient, with its original scalar, not
a monic replacement. The actual \(\overline{\mathcal D}\)
is the discriminant of the *monic hull*, but as a
parameter polynomial has leading coefficient \(6\)
at 19. Use this nonmonic factor in both methods.

* Standard computes \(\overline{\mathcal D}^{70}\)
  once, requires degree 840 and exact division, then
  exact recombination to the input.
* Direct performs 70 successive exact short divisions
  by the same nonmonic degree-12 factor. There are fewer
  than 5.8 million coefficient updates. Recombine
  independently and require the same exact output.
* Check degree 5520, unit leader, coprimality with
  the degree-12 reduced discriminant, and the unchanged
  \(C_0\) multiplicity 12 (as a gcd with \(C_0^{13}\))
  against the exact census. Report exact coefficient
  hash, full ascending array, and no new residue screen.

Both modes passed with the same literal stdout and
empty stderr, within a 12-second cap per mode and
one active process at a time. The full array is in
[`expected.txt`](expected.txt); see the
[run receipt](RECEIPT.md) for exact hashes and inputs.
No interpolation, factorization, field extension,
diagonal valuation test or new K screen ran.

~~~sh
sha256sum -c SHA256SUMS
bash divide70.sh
bash divide70.sh direct
~~~
