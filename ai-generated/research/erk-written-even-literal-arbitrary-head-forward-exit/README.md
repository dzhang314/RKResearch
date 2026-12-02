# A forward-only exclusion of the even literal one-head chart

## Statement and proof plan

Let \(q\in\{6,7,8,9,10\}\), \(n=q-1\), and \(r\ge1\) be
arbitrary. Work over a characteristic-zero field \(K\).
Suppose an original strictly explicit RK tableau satisfies ordinary
order \(2q\), and write \(E_j,F_j\) for its genuine rooted space
and its pure subspace (grade is rooted size minus one).
Let \(C=\operatorname{diag}(c)\) for the original clocks \(c=A1\).
For \(P_j\) denoting polynomials of degree at most \(j\), suppose
\[
 F_{q-1}=U+wP_{r-1}(c),\qquad F_q=U+wP_r(c) .                 \tag{1}
\]
Here \(U\) is \(C\)-invariant and \(w,Cw,\ldots,C^rw\) are
independent modulo \(U\). For the **physical last** stage \(t\),
suppose only that \(b_t\ne0\) and \(e_t\in E_q\).
Then this chart is impossible, at any width and with no degree
bound on the finite head length \(r\). The original clock
\(c_t=1\) and exact normalized Legendre marker are both earned,
not assumed.

There is **no physical rawness hypothesis on \(U\)**. Only ordinary
pooled weights, not individual weights, will be used to pay the
first local mixed reads. Alignment, reverse ranks, and a weight
count are unnecessary. This is a written chart exclusion, not
a Lean proof of it or an unconditional stage bound.

The [arbitrary-head numerator theorem](../erk-written-even-literal-arbitrary-head-numerator/README.md)
already proves that the head coefficient \(Q\) in the earned
marker (2) is zero. The new step closes \(Q=0\)
forward. Once every model has opened, each further reveal pays
one new linear factor. At the two fixed late cuts where the
residual head degree is two and one, prove that all model support
has survived; their two factors are then incompatible. The
three initially shorter rooms use the last opening itself.

## 1. Earn the physical marker and the actual original read count

The paid one-root identity
\(b(I-C)v=bAv\) applies to \(v=e_t\in E_q\), because its
two tree extensions require order only through \(q+2\le 2q\).
As \(t\) is the strict physical last index, \(Ae_t=0\);
hence \(b_t(1-c_t)=0\) and \(c_t=1\).
Every genuine \(F_{q-1}\) vector vanishes at \(t\) by the paid
rooted product with \(e_t\) and \(b_t\ne0\), with size at most
\((q-1)+q+1=2q\). Then (1) propagates this zero read to \(F_q\),
since \(U,w\subset F_{q-1}\) and scalar clock multiplication
preserves a zero at this coordinate.

The genuine decomposition \(E_q=P_q(c)+F_q\) now writes
\(P(c)=e_t+u+Q(C)w\) with \(P\in P_q,\ u\in U,\ Q\in P_r\).
The pure correction vanishes at both \(t\) and the original
origin, and \(b C^j\) annihilates it for \(0\le j\le q-1\)
by genuine rooted weights. Thus \(P(0)=0,\ P(1)=1\),
and the paid ordinary scalar moments of \(X^j P\) all equal
\(b_t\). The
[published normalized terminal-marker shape](../erk-written-even-literal-marker-lobatto-shape/README.md)
therefore gives
\[
  (X D)(c)=e_t+u+Q(C)w,\qquad
  D=\frac{L_q'}{q(q+1)},                                      \tag{2}
\]
with \(L_q\) the shifted Legendre polynomial normalized at 1.
All hypotheses of the pinned nonzero-numerator exclusion are
now earned: actual flags and independent marks, same physical
last living stage, normalized marker and its actual correction,
and the fixed degree \(q\). That theorem needs neither a raw
correction nor a bound on \(r\), and forces \(Q=0\).

Extend scalars to a splitting field of this fixed \(D\); all
original order identities, subspace ranks and nonzero bits persist.
Its \(n\) simple model roots \(S\) are distinct and avoid \(0,1\).
The fixed algebraic facts about them can be proved in the real
splitting field and transfer under an embedding into a common
splitting extension of \(K\). This does not order \(K\) or its
original clocks.

If a degree at most \(q\) scalar polynomial has
values in \(F_q\), the scalar moment tests through degree \(q-1\)
force it into the \(L_q\)-line: the rational Gram block on
\(P_{q-1}\) is nonsingular, as witnessed by the positive real
integral of a square. Its value at 1 is zero by the terminal
pure read, so the polynomial is zero. Consequently
\(\dim E_q=q+1+\dim U+r+1\).
The true pure spaces vanish at the distinguished original origin,
which has numerical clock zero. The anchored grade-\(q\) room
has codimension one in \(E_q\) and contains both \(U\) and
\(e_t\). Its quotient by \(U+Ke_t\) therefore has rank \(q+r\).

To read a physical prefix, use the independent corrections from
\(U_x\), the part of \(U\) supported on the actual fibre of
clock \(x\). These are genuinely in \(U\) by applying clock
projectors to its invariance. A prefix on that fibre allows
precisely the pair values \((f(x),v(x))\) for which
\(f(x)1+v(x)w\) on the prefix can be cleared by \(U_x\).
At zero use \(f(0)=0\) throughout. Retain the whole physical
chronology, except for the terminal row. Appending one physical
row adds at most one scalar condition: the restriction of the
new \(U_x\) prefix onto the old one is onto and there is only one
new coordinate. Call a strict drop a reveal. At once this gives
at least \(q+r=n+r+1\) reveals: if all conditions are satisfied,
the input is clearable on the full prefix. The kernel on the
anchored grade-\(q\) room is exactly \(U+Ke_t\). Using local pair
values rather than the rank on a parameter subspace can only
increase the count of reveals.

Grade-\((q-1)\) input has anchored scalar model \(f\in XP_{n-1}\),
head polynomial \(v\in P_{r-1}\), and a genuine \(U\) correction.
Its true advance has scalar model \(Jf\), where \(J\) is
integration from zero, and head polynomial in \(P_r\).
For any permitted input pair choose the independent corrections
to make it zero on *every* actual predecessor of the next
reveal. Strictness makes the advance zero through the reveal,
so the primitive and its new head coefficient satisfy the next
prefix's conditions. No physical row or tap has been replaced.

On \(K^S\) let \(\mathcal J\) be evaluation on \(S\) of the
primitive of the unique anchored degree-\(n\) interpolant of the
given values, and set \(H=\mathcal J^{-1}\).
Invertibility follows because a kernel primitive of degree at
most \(n+1\) has a double zero at zero and \(n\) additional roots.
All entries of \(\mathcal J\) are nonzero by the exact
[split-prime tests](../erk-written-even-literal-length-two-forward/README.md#exact-scalar-replay).
These split-prime tests use all ordered pairs of distinct reduced
roots as well as diagonal entries. The degree, leading scale and
root simplicity persist at each used prime, and no cardinal or
integration denominator vanishes there. A vanishing algebraic
entry would therefore reduce to a zero test at a prime above that
prime in the splitting field. No Galois-transitivity assumption or
test at arbitrary actual tableau clocks is used.

## 2. All models open, and only then can one complete

In the \(Q=0\) marker, if \(x\notin S\cup\{0,1\}\) is an
actual clock, then \(1_x\in U_x\) by division by \(xD(x)\).
At \(1\) the nonterminal constant \(1_1-e_t\) likewise belongs
to \(U_1\). Since \(b\) annihilates the genuine pure space \(U\),
all the ordinary pooled masses away from \(S\cup\{0,1\}\) vanish
and the unit mass equals \(b_t\). This does not make individual
signed exterior weights zero.

The scalar order rule now equals the fixed Lobatto rule on
\(\{0,1\}\cup S\): division by \(X(1-X)D\) reduces degree at most
\(2q-1\) using the fixed \(X(1-X)\) orthogonality of \(D\), then
interpolation gives uniqueness. Every interior weight is nonzero,
as the fixed test \(X(1-X)(D/(X-\gamma))^2\) reads only the pool
at \(\gamma\) and has positive real integral. The tested value at
\(\gamma\) is nonzero; the same nonzero algebraic ratio holds
over the splitting extension. Hence each model clock really
occurs and its full constant-one read cannot be cleared by \(U\).

The first reveal on a model \(\gamma\) is one nonzero linear
equation in \(f(\gamma),v(\gamma)\). To see that both coefficients
are nonzero, use the genuine anchored scalar cardinal of
\(\gamma\) with zero head. If the first equation is
\(f(\gamma)=0\), the cardinal can be cleared through all its predecessors;
the new equation on the strictly zero output then forces
\(\mathcal J_{\gamma\gamma}=0\). If the first equation is
\(v(\gamma)=0\), the cardinal also passes that equation. The
full nonzero pooled weight prevents the constant from clearing
on the full fibre, so a second independent equation with
a nonzero scalar coefficient must occur. The same cardinal
can be cleared through the strict predecessors of that row;
the two equations on the zero output force its primitive
\(\mathcal J_{\gamma\gamma}\) to vanish again. Thus the first
local read is an opening
\[
                          f(\gamma)=z_\gamma v(\gamma),
             \qquad z_\gamma\ne0 .                            \tag{3}
\]
A second independent read completes the model, meaning that
\(f(\gamma)=v(\gamma)=0\). No model can complete while another
model \(y\) is unopened: use the zero-head cardinal at \(y\)
through the predecessors of the completion and then use
\(\mathcal J_{\gamma y}\ne0\). At each clock outside \(S\),
including possible zero peers and nonterminal unit peers, a
reveal is head-only, \(v(x)=0\), since the scalar part is
anchored or clearable. Such a clock never reveals twice.
These arguments concern actual prefix restrictions; coincident
clocks are neither assumed absent nor merged.

Let \(\gamma\) be the last model opening, and let \(m\) be the
number of head-only reveals before this opening. Then \(m\le r\):
otherwise the grade-\(q\) output head of degree at most \(r\)
must vanish on \(r+1\) distinct already paid labels. The
zero-head free scalar cardinal at \(\gamma\) through the last
opening would then force its nonzero diagonal primitive zero.

For the remaining cuts let \(\Omega\) be the monic hull of the
paid head-only labels, or 1 if none. At an already open model the
collected constraints imply \(f=zv_0\), with
\(z(\alpha)=z_\alpha\Omega(\alpha)\ne0\); here the actual input
head is \(\Omega v_0\). At the models still free, the scalar
values are independent of \(v_0\): arbitrary values on all \(S\)
have a genuinely anchored degree-\(n\) interpolant. Thus the
actual input room on \(S\) is \(zP_{r-1-\deg\Omega}\) plus
the independent free coordinate axes, with \(P_{-1}=0\).
The value of \(z\) at a free model is immaterial. The output room
uses degree \(r-\deg\Omega\) and the newly paid constraint.
In this description the newly paid head-only root multiplies
the old room by its clock factor on \(S\); free axes are
unchanged as subspaces. After all openings a completion at
\(a\in S\) also adds the linear root \(X-a\) to the output
head (and the corresponding scalar already satisfies (3)).
Keep all these factors in \(\Omega\), including previous
completions, and define \(z(\alpha)=z_\alpha\Omega(\alpha)\)
on all models: its zero support is exactly the set of completed
models. Every subsequent reveal contributes one distinct
factor, as a completed fibre cannot reveal again.
Thus a normal next step at \(a\) after the openings means
\[
             \mathcal J(zP_k)\ \subseteq\ (C_S-a)\,zP_k ,
             \qquad k=r-1-\deg\Omega,                          \tag{4}
\]
where \(C_S\) multiplies by the model coordinates, not by
physical abscissae in physical order. The same rule holds with
one free axis if \(a\notin S\).

## 3. The fixed scalar comparisons

The available [fixed comparisons](../erk-written-even-literal-length-two-forward/README.md#2-the-fixed-scalar-tests-are-degree-uniform)
give three tests used below.

* For a full-support \(z\) and \(k=1,2\), invariance of
  \(zP_k\) under \(H(C_S-a)\) requires either
  \(a=0,\ z\propto X^j,\ 1\le j\le n-1\), or
  \(a=1,\ z\propto X^2D'/(X-1)^d,\ 0\le d\le k+1\).
  The cited proof uses \(2k<n\) and \(k+2<n\), valid for
  both these residual degrees since \(n\ge5\).
  A model \(a\) is permitted as input: \((C_S-a)z\ne0\) and
  multiplication by \(X-a\) is injective on the room because
  at least \(n-1>k\) nodes are left. The two fixed profile types
  cannot become one another by the first of the distinct factors
  \(X,X-1\): their signs over the real splitting field are constant
  versus alternating at the ordered model roots. This
  nonproportionality of fixed vectors persists under extension.
* In (4) with \(k=1\), the support of \(z\) cannot be a
  **proper nonempty** subset \(T\) of \(S\). If \(|T|\le2\),
  \(zP_1\) is the entire coordinate space on \(T\), and a
  nonzero column of \(\mathcal J\) cannot vanish outside \(T\).
  If \(|T|\ge3\), multiplication by \(C_S-a\) is still
  injective on \(zP_1\) (at least two test nodes are left).
  Equality in (4) gives the \(H(C_S-a)\) invariance.
  At a missing node the commutator
  \([H(C_S-a),C_S]=(C_S-a)-X^2D'\lambda(C_S-a)\) forces
  \(\lambda((C_S-a)z)=0\). On the at least three supporting
  nodes the residual degree-two comparison gives
  \(H(C_S-a)z=A_0z\), \(A_0\ne0\): indeed the ratio
  \(H(C_S-a)z/z\) and the ratio \(H(C_S-a)C_Sz/z\)
  are affine there, and their commutator difference is \(X-a\),
  forcing the first ratio constant. Both sides of the resulting
  eigenvector equation vanish at missing nodes too. To see the
  consequence on all \(S\), let \(U_z\) interpolate \(z/X^2\)
  and \(g=(X-a)U_z-\lambda(z)D\), of degree at most \(n-2\)
  by the zero read just found. The eigenvector equation becomes
  \((2-A_0)g+Xg'=A_0aU_z\) by removing its only possible
  leading multiple of \(D\). If \(\deg U_z=n-1\), the highest
  power forces \(a=0\); otherwise \(g=(X-a)U_z\) and the least
  nonzero power forces \(a=0\), as in the fixed proof.
  The equation then makes \(g\) a monomial, so \(z=Xg\)
  on all \(S\), inconsistent with a missing node.
* A one-free room \(zP_k+Ke_\gamma\), full off \(\gamma\),
  cannot be invariant under \(H(C_S-a)\) when \(a\ne\gamma\)
  and \(k=0,1\). Here \(e_\gamma\) is a virtual model axis.
  The cited proof uses only \(k+2<n-1\), which holds here.
  In brief the Cauchy column \(He_\gamma\) gives
  \(X^2D'/z=(X-\gamma)L\) off \(\gamma\), with \(\deg L\le k\).
  The constant multiplier identity on those nodes clears to a
  first-order polynomial equation for
  \((1-X)^2(X-\gamma)^2L\). Both distinct roots 1 and \(\gamma\)
  would have to equal \(a\).
* No full-support profile from the \(k=1\) first test has \(Hz/z\)
  affine off one model \(\gamma\). On a monomial \(X^j\), \(j\ge2\),
  the ratio is \(j/X\). On \(X\) it is \(1/X-D'/D(0)\).
  A hypothetical affine \(A+BX\) off \(\gamma\) makes
  \((X-\gamma)(1-XD'/D(0)-AX-BX^2)\) a linear multiple of \(D\).
  From coefficients \(n+1,n,0\) it forces
  \(\gamma=n/[2(n+1)]\) with \([X^{n-1}]D/[X^n]D=-n/2\);
  coefficient \(n-1\) then requires
  \(\gamma=(n-1)/(2n+1)\) using
  \([X^{n-2}]D/[X^{n-1}]D=-n(n-1)/(4n+2)\).
  These rational values differ. For the other family let \(B_d\)
  be the Taylor polynomial of \(D'/D\) at 1 of degree \(d-1\),
  zero when \(d=0\). The doubly anchored interpolant is
  \(X^2(D'-B_dD)/(X-1)^d\), giving the ratio
  \((d+2)/(1-X)-B_d\) by the Jacobi equation.
  Here \(0\le d\le2\), so clearing the nonzero linear
  denominator rules out affinity on the \(n-1\ge4\) other nodes.

We also use the consecutive-opening test in the same fixed
proof. Explicitly, for a full-support \(z\) and distinct
\(\alpha,\gamma\in S\), it is impossible that both
\[
 H(zP_1+Ke_\gamma)=zP_0+Ke_\alpha+Ke_\gamma,\qquad
 H(zP_1)=zP_0+Ke_\gamma                                         \tag{5}
\]
hold. Indeed \([H,C_S]=I-X^2D'\lambda\), where \(\lambda(v)\)
is the leading slot of the interpolant of \(v/X^2\) divided
by the leading coefficient of \(D\). If \(\lambda(z)=0\),
the second equality makes \(Hz\) supported at \(\gamma\)
by commuting on \(z,C_Sz\); then \(z\) is proportional to
\(\mathcal J e_\gamma\), which has a nonzero leading slot,
a contradiction. Otherwise the same commutator gives
\(X^2D'/z\) affine off \(\gamma\). In the first equality
\(He_\gamma\) is proportional to \(z\) on the at least three
nodes off both axes. Its Cauchy column is proportional to
\(X^2D'/(X-\gamma)\) there; so the affine function is
proportional to \(X-\gamma\) everywhere off \(\gamma\).
Thus \(z=\mu He_\gamma+\eta e_\gamma\), with \(\mu\ne0\).
The second equality makes \(H^2e_\gamma/He_\gamma\) constant
off \(\gamma\). The fixed ratio is
\(2/(1-X)-2/(X-\gamma)+2/\gamma\), by differentiating the
doubly anchored interpolant of the Cauchy column as in the
cited proof. Cross multiplication would give a degree-two
identity from at least four nodes, but its value at 1 is
nonzero. This proves the test.

## 4. The last opening and its successors give a contradiction

Put \(k=r-1-m\), where \(m\le r\) is from Section 2.
At the last opening all \(n\) models have begun and no model
has completed, and the arriving hull has \(m\) distinct
roots outside \(S\). There are at least \(r+1-m=k+2\)
actual subsequent reveals. Use the following exhaustive cuts.

**If \(k\ge2\),** inspect the input cuts after \(k-2\) and
\(k-1\) subsequent reveals, so their residual head degrees
are two and one. Both have a genuine next reveal by the count.
At the degree-one cut (4) and the missing-support test in
Section 3 rule out any proper nonempty model support.
If support were empty there, consider the earlier step that
completed the last model. Just before that step, the residual
head degree was at least two (the degree-one cut had not been
reached). Its remaining one model axis was then a genuine
allowed input, by a constant residual head and anchored
interpolation. The completion would send it into zero on
all models, contrary to invertibility of \(\mathcal J\).
The degree-one cut thus has full support. Since completions
never restore support, the immediately preceding degree-two
cut was full too, and the intervening factor was exterior.
These are consecutive full-support \(P_2,P_1\) cuts, with
profiles \(z\) and \((C_S-a)z\) for the first reveal clock
\(a\). Full-support rigidity makes each next clock 0 or 1,
and they must differ because each such original fibre can
reveal only once. The two fixed profiles cannot be related
by the first clock factor, completing the contradiction.
No rigidity statement at a degree higher than two is used.

**If \(k=1\),** use the last opening itself. Before this
row the actual model input room is \(zP_1+Ke_\gamma\);
after it the output allowance is \(zP_2\). Choose the
irrelevant old \(z(\gamma)\) to be the new nonzero value.
Both rooms have dimension three and so strict advance and
invertibility force
\[
                              \mathcal J(zP_1+Ke_\gamma)=zP_2 .
\]
The first subsequent reveal applies (4) to \(zP_1\); the
first fixed test gives a full-support fixed profile \(z\).
But the last-opening equality implies \(Hz\in zP_1+Ke_\gamma\),
so \(Hz/z\) is affine off \(\gamma\). The third fixed
test contradicts this. No assumption about earlier head-mark
timing is needed for this case.

**If \(k=0\) or \(k=-1\),** first show there is no head-only
mark between the last two openings. If there were, use the
*last* head-only mark in that interval. Its predecessor
room has exactly one free model and polynomial part
\(P_{r-1-(m-1)}=P_{k+1}\), hence degree zero or one.
The strict advance on that mark, whose clock is outside
\(S\), gives forbidden one-free invariance by Section 3.
The last two openings are therefore consecutive effective
reveals, although other ineffective physical rows may intervene.

If \(k=0\), the penultimate and last openings give exactly
(5), by the common unchanged hull, the two then one free
axes, and equal dimensions three then two, respectively.
This is impossible.

If \(k=-1\), both original inputs before the penultimate opening
are just the free axes \(e_\alpha,e_\gamma\). The output
allowance is a full-support line plus \(Ke_\gamma\).
Although the two columns of \(\mathcal J\) are independent
on all of \(S\), their restrictions to \(S\setminus\{\gamma\}\)
must be linearly dependent because the output allowance has
only one dimension there. Thus a nontrivial combination of
their primitive polynomials is zero on \(S\setminus\{\gamma\}\).
It has a double zero at 0 and degree at most \(n+1\), so if
nonzero it is a scalar multiple of \(X^2D/(X-\gamma)\).
At any model different from \(\alpha,\gamma\), its derivative
is zero because both cardinal inputs vanish, while the latter
polynomial has a simple root there. This forces the combination
zero, contrary to the independence of the primitive columns.

All cases contradict the genuine original flags. In particular
the last-opening switch closes the length-two physical-last
chart instead of merely forcing its next two marks. None of the
other width-specific charts need have the literal axis or
the hypotheses (1).

## Physical-lastness and replay boundaries

The same result applies with an original last-*living* \(t\)
when \(F_q\cap\ker\operatorname{diag}(b)\subseteq U\), by the
genuine prefix crop proved in the arbitrary-head numerator
packet: omitted rows are all raw, restriction preserves order
and the rooted grades, and the raw-kernel condition preserves
all marked head independence of (1). Without such a guard
or a separate floor/crop argument we do not replace last living
by physical last.

The fixed all-entry and omitted-terminal guards needed by the
two written packets are replayed in the exact pinned sibling
folder. The new last-opening comparison uses no numerical
approximation, bounded search, or reverse Lean assertion.
