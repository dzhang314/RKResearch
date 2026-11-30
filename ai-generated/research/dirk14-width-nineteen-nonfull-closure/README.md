# Real DIRK14 at width nineteen: the original \(E_{11}\) must be full

**Result.** Every real ordinary physically lower-triangular
width-19 order-14 RK tableau has \(E_{11}=\mathbb R^{19}\).
No assumption on the original terminal clock, individual weight
signs, repeated clocks or a common diagonal is needed. Therefore
every candidate lies in one of the four already identified **full**
\(E_{11}\) double-gain staircases, with the actual terminal mark
and \(C(2)\). This does not exclude those four cases or change
the documented real bound **19–21**.

Use the independent
[original \(C(2)\) proof](../dirk14-width-nineteen-nonc2-fifth-head-closure/README.md),
[nonterminal hidden-cubic ingress](../dirk14-width-nineteen-nonfull-hidden-cubic/README.md),
[terminal-one exclusion](../dirk14-width-nineteen-nonfull-terminal-one-exclusion/README.md),
and [four-clean and 15-label exclusion](../dirk14-width-nineteen-nonfull-fifteen-label-exclusion/README.md).
A non-full candidate would have actual \(D_1=0\), \(c_s\ne1\),
a genuinely full \(E_{12}\), and \(d=D_2\) on \(r_d=13\)
or \(14\) distinct labels. Its actual first forward row is
zero, the genuine cubic \(h=Ac^2-c^3/3\) is nonzero and
\(b,d\)-silent, and
\[
 M_j=\operatorname{Ann}E_{13-j}=dP_{j-2}(c),\quad 2\le j\le6,
 \qquad dP_5(c)\subset M_7,\quad \dim M_7=7.
\]
Clock reflection gives the same stated polynomial bands in \(Y=1-C\).
Use \(K=\{u:u_1=0,\ b\odot u=d\odot u=0\}\subset F_6\).
The maximal \(C\)-invariant \(U\subset F_6\) contains \(K\)
and satisfies \(1\le z=\dim U\le2\) by the
[localized-pure theorem](../dirk14-width-nineteen-nonfull-localized-pure-core/README.md).
Use its exact pure strips
\[
 F_6=U\oplus wP_{r-1}(c),\qquad F_7=U\oplus wP_r(c),\qquad
 Z_8=F_7+CF_7=U\oplus wP_{r+1}(c),\quad r=5-z.
\]
Every member of \(U\) vanishes on every actual \(b\)-active row:
localize at any clock, use \(bU\subset dP_4\) by \(6+7=13\),
and the at least twelve other \(d\)-labels kill the localized
polynomial. At a singleton actual \(d\)-label it also vanishes
on its dirty row, because \(U\) is clock-localizable and \(d\)
annihilates \(E_{11}\). At any clean row (\(d_i=0,b_i\ne0\)),
all \(F_6,F_7,Z_8\) vanish by \(bF_6\subset dP_4\),
\(F_7=F_6+CF_6\) and the definition of \(Z_8\).
Such a row has \(e_i\in E_7\); at most one clean row can share
a clock because its \(E_7\) scalar profile reads the same value
of \(e_i\) on all clean rows at that clock. A clean row
with forward clock zero must be the actual first row: any
other \(e_i\) has scalar profile \(H_i(0)=0\) by reading the
true first row, but \(H_i(c_i)=1\) by reading itself.

We use two previous signed gates in the following explicit forms.
A physical contrast \(\theta=bP(Y)-dL(Y)\), supported only
on clean rows, cannot be nonzero with \(\deg P\le3,\deg L\le1\):
the [hidden-cubic two-pivot proof](../dirk14-width-nineteen-nonfull-hidden-cubic/README.md),
§§2–3, uses only these caps, the actual \(M_j\) and support,
not the origin of \(P,L\) as products with \(h\). In particular
it allows the unique early clean reflected zero and the
mixed chronology there. With \(\deg P\le4,\deg L\le2\),
any nonzero contrast needs at least four distinct clean
support labels by the 3-label Gauss test of the
[15-label proof](../dirk14-width-nineteen-nonfull-fifteen-label-exclusion/README.md),
§1. When \(P=0\) and the contrast is clean-supported,
\(dL=0\) as it is supported only on \(d\), hence the
contrast is zero. Conversely \(\theta=0\) forces \(P=0\)
by testing against \(P\), using \(\int P^2\) and the
true \(d\) moments through eleven. Forward and reflected
clock versions of the degree and support caps are equivalent.

## 1. Two actual scalar meshes and their head fits

The two proven \(E_8\) dispatch cases give a nonzero
scalar polynomial \(S\) whose evaluations are in \(Z_8\):
* If \(CF_7\not\subset E_7\) (head exit), \(S\) is monic
  degree eight, from the actual scalar projection of
  \(c^8\) into \(E_8=P_7(c)\oplus Z_8\).
* If \(CF_7\subset E_7\) (scalar exit), \(S\) is the
  normalized fixed degree-seven polynomial \(xR_6(x)\)
  for weight \(x\,dx\), from the one nonzero scalar
  projection of \(Z_8\) into \(E_7=P_7(c)\oplus F_7\).

These are the exact constructions in the
[localization paper](../dirk14-width-nineteen-nonfull-localized-pure-core/README.md),
§1. Both have \(S(0)=0\), \(\int S P_5=0\).
Both vanish at every actual clean row because \(S(c)\in
Z_8\). In the genuine chart write \(S(c)=u_0+w Q(c)\)
with \(u_0\in U,\deg Q\le r+1\).
The scalar-exit mesh has six simple interior roots
and the true origin. The head-exit mesh, in reflected
\(y\), is of the form
\[
                       S(1-y)=(y-1)(J_7(y)+\lambda J_6(y)),
\]
with \(J_j\) the monic degree-\(j\) orthogonal polynomial
for \((1-y)\,dy\). Indeed division by its anchor
factor \(y-1\) leaves a monic degree-seven polynomial
orthogonal through degree five for that weight.
No restriction on its roots outside the actual supporting
clean clocks is needed for the norm below.

**Rank two.** If \(F_4\subset K\), the 15-label proof and
the exact 19 physical slots give \(r_d=13\), thirteen
singleton dirty rows, four distinct clean rows and
\(F_4=U=K\) the two genuine ghost axes. Its \(w\) has a
degree-at-most-four polynomial value \(P\) on dirty
rows and \(bw=dL_2\), with all ghost values cleaned.
If \(F_4\not\subset K\), some \(v\in F_4\setminus U\)
exists. Otherwise \(F_4=U\) by ranks; its localized
members have \(dv\in dP_4\) by their true fourth grade,
and at least twelve other dirty labels force their
\(d\) products zero; \(bU=0\) then implies \(U=K\),
contradiction. For any \(v\in F_4\), \(C^2v\in F_6\);
in rank two the independent head powers in \(Z_8\)
through degree four force its \(F_6\) head multiplier
to be constant. For the chosen \(v\) it is nonzero,
and we can take \(w=v\) as the new head (shift by \(U\)
and rescale). Thus again \(dw=dP(c),\ bw=dL_2(c)\)
for \(\deg P\le4,\deg L_2\le2\), from genuine fourth
grade. \(P\ne0\) as otherwise the pointwise signed
equalities give \(w\in K\subset U\).
In the silent case \(P\ne0\) as well, since otherwise
\(w\) is zero on dirty rows, clean rows, the cleaned
ghosts and the anchored first row.
In both cases \(\theta=bP-dL_2\) is a nonzero actual
clean contrast and needs at least four labels.

At rank two, at most one dirty label can contain two
or more actual \(d\) rows: in the visible case at least
four clean rows and one genuine ghost leave at most
14 physical dirty rows among \(r_d\ge13\) labels; in
the silent case all are singleton. Thus \(u_0\) is
pointwise zero on dirty rows at at least twelve distinct
labels. Comparing the \(S\) representation at those
labels gives the exact polynomial identity \(S=P Q\)
(degrees at most eight). If \(A\) is the monic hull of
the actual support of \(\theta\), then \(A\mid Q\):
at each such clean root of \(S\), \(P\ne0\).
But \(\deg Q\le4\). Hence exactly four labels support
\(\theta\), \(Q\) is proportional to their hull,
and \(P\) is the complementary degree-three fixed
factor or degree-four moving factor, respectively.

**Rank one.** Then \(U=K\) is the single genuine ghost
axis and is generated by the true \(h\) of grade three.
The fourth is necessarily visible (\(f_4\ge2\)).
The head cap \(C^2F_4\subset F_6\), using the independent
powers in \(Z_8\) through degree five, gives
\(F_4\subset U+wP_1\). If \(f_4=3\) then \(w,Cw\in F_4\).
Both \(dw,dCw\) are \(dP_4\), and comparing on the raw
dirty labels gives \(w=P\) of degree at most three on
them. Independently \(bw=dL_1\) with \(\deg L_1\le1\):
first \(bw,b C^3w\in dP_4\) by the genuine \(F_6\)
band, and compare degrees at the at least 13 labels.
Thus \(bP-dL_1\) is clean-supported and is killed by
the universal cubic gate. This forces \(P=0\), and
\(w=0\) at every dirty row and every \(b\)-active clean
row; there can then be only a ghost component, contrary
to its head rank. Therefore \(f_4=2\).
Separately \(f_5=4\) is impossible here: its head cap
would give \(F_5=U+wP_2\). Each of \(dw,d Cw,d C^2w\)
is in \(M_7\), and any one escaping \(dP_5\) fills
the extra dimension with an actual \(d\)-supported
vector. By the fixed Radau theorem in the 15-label
proof, §2, that would leave at most two clean rows.
Hence all three are in \(dP_5\); comparison with
\(d C^2w\) gives degree at most three for \(w\) on
the dirty rows, and the same cubic contradiction.
So this genuine rank-one chart has \(f_4=2,f_5=3\).

Choose \(v\in F_4\setminus U\), subtract its genuine
grade-three ghost component in the strip, and write
\(v=w R(c)\) with \(R\) a nonzero affine polynomial
(constant allowed). The true fourth signed trace
is \(dv=dP(c)\), \(\deg P\le4\), and \(bv=dL_1(c)R(c)\)
using \(bw=dL_1\) as before. \(P\ne0\) since \(v\)
escapes \(K\). The clean contrast \(\theta=bP-dL_1R\)
has hull \(A\) on at least four supporting clean
labels. From \(S(c)=u_0+wQ(c)\), now \(u_0\) is
pointwise zero on every dirty row; comparison there
gives the exact polynomial identity \(S R=P Q\)
(degrees at most nine). Thus \(A\mid Q\), as \(P\)
is nonzero at each supported clean root. Write
\(Q=A L\), \(S=A B\), so
\[
                   B R=P L,\qquad
                   4\le\deg A\le5,\quad \deg L\le1 .
\]
This leads to the following exhaustive polynomial cases.

* If \(L\) is constant and \(\deg B\le3\), then
  \(w=B/L\) on all dirty rows: use \(wR=P\) when
  \(R\ne0\), and \(wQ=S\) at any root of \(R\), since
  such a root cannot lie in \(A\) (\(P=0\) there would
  contradict effective clean support). This gives
  the impossible universal cubic contrast \(b(B/L)-dL_1\).
  If \(L\) is constant and \(\deg B=4\), then \(R\)
  is constant by \(\deg P\le4\), and \(P\) is a
  complementary moving quartic with \(\deg A=4\).
* If \(L\) is affine and divides \(R\), then
  \(P\) is proportional to \(B\), \(\deg A=4\);
  the possibilities are exactly the complementary
  fixed cubic or moving quartic.
* If \(L\) is affine and does not divide \(R\),
  then \(L\mid B\); write \(B=L B_0\) with
  \(\deg B_0\le3\), so \(P=B_0 R\).
  Again \(w=B_0\) on all dirty rows. At a root of
  \(R\), neither \(A\) (by effective clean support)
  nor \(L\) (by coprimality) vanishes, so \(wQ=S\)
  supplies that value even at the pole.
  The universal cubic contrast \(bB_0-dL_1\)
  is impossible.

In the cubic-contrast cases, the actual equality on
dirty rows plus \(bw=dL_1\) shows the new contrast
is supported only at clean rows. Vanishing of its
scalar polynomial forces \(w\) zero on dirty and
clean rows; subtract its actual ghost component
and get no head. No division by an unevaluated
physical \(R\) or \(L\) is used.

We have therefore reduced *both* invariant core ranks
and every actual remaining support count to two fixed
forms: the complementary cubic of the scalar-exit mesh,
or the complementary quartic of the moving head-exit
mesh, each with four actual clean support clocks.

## 2. The physical reverse pivots

Use the true reversed triangular transpose \(N\) and
reflected clock \(Y\). For the fixed complementary
cubic all support clocks have reflected \(y\ne0\):
the fixed forward Radau mesh is the origin and six
strict interior sites. At the first actual row of
the signed contrast with reflected clock \(u\),
its grade-four commutator lies in \(M_6=dP_4\)
and vanishes there, so its literal diagonal is zero.
The true primitive through \(M_5\) gives \(JP(u)=0\).
The independent all-140 fixed reflected Radau replay
below excludes this for every ordered omitted root
and complementary three-root factor. It also includes
the possible reflected endpoint 1.

For the moving complementary quartic, the first
actual contrast row in reverse cannot have \(y=1\):
any clean forward \(c=0\) is literally the original
first stage, hence last in reverse, and there are
four distinct effective clean clocks. At a first
\(u\ne0,1\), the same actual grade-six diagonal
refund and the primitive shifts through \(M_5,M_6\)
give
\[
                             JP(u)=J[yP](u)=0 .
\]
The parameter-free moving-mesh theorem in the
[degree-260 norm certificate](../dirk14-width-nineteen-nonfull-moving-mesh-norm/README.md)
proves that no real \(u\ne0,1\) can satisfy both
for a quartic factor excluding \(u\). That certificate
retains exact guard \(J_6(u)\ne0\) from the adjacent
Jacobi recurrence and treats every root selection,
including potential repeat of the forced endpoint
in the unused mesh.

Finally consider first reflected \(u=0\). As the mesh
has both endpoints, its orthogonality through \(P_5\)
gives the fixed Lobatto hull \(y(y-1)D_6(y)\) up to
scale, where \(D_6=L_7'/56\). The actual contrast
\(\theta\) is nonzero at this clean \(c=1\) row, so
\(P\) does not have \(y=0\) as a root. Use \(Y\theta\)
to skip it. At its first proper nonzero pivot \(a\)
we are at an interior omitted Lobatto root: \(y=1\)
could only be the last reverse row, and three other
distinct effective clean labels follow the initial zero.
The true grade-five input \(Y\theta\) is zero through
the earlier clean \(y=0\); the
[clean-origin grade-seven slice](../dirk14-width-nineteen-nonfull-hidden-cubic/README.md),
§2, therefore puts its actual commutator in \(dP_5\)
and refunds this literal diagonal. Its genuine
primitive of grade six is zero at the pivot except
for its scalar \(JP\) part with multiplier \(y\):
it gives \(J[yP](a)=0\). The exact all-90 Lobatto
replay below checks this is nonzero for each possible
quartic among the other roots excluding \(0,a\).
It permits \(y=1\) to be a root of \(P\).

All physical alternatives for a non-full \(E_{11}\)
are impossible. The original tableau therefore has
full \(E_{11}\).

## Exact replay and Lean scope

~~~sh
python3 -B verify_inputs.py --repo /path/to/RKResearch
python3 -B replay.py
lean -j1 NonfullClosure.lean
sha256sum -c SHA256SUMS
~~~

The separate moving norm packet includes the proof of
its exact degree and full leading coefficient plus its
own stand-alone modular replays. This packet independently
checks all 140 fixed reflected Radau and all 90 fixed Lobatto
primitive numerators (at two good split places for Lobatto).
The symmetric-product reasoning concerns only fixed
algebraic roots. Module-style Lean checks the finite
products and arithmetic dispatch. Neither this nor the
moving norm represents the physical tableau proof as a
single native Lean theorem.
