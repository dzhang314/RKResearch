# The compensated zero-fifth rank-nine reverse-slack chart is empty

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field \(K\) with
\(16!\ne0\). Use rooted grade (tree size minus one), with original
pure and full spaces \(F_j,E_j\) and \(f_j=\dim F_j\).
Put \(c=A\mathbf1\), \(C=\operatorname{diag}(c)\), \(y=1-c\),
\(N=A^{\mathsf T}\), \(s=Nb-yb\), and \(d=2N(yb)-y^2b\).
Assume the following pure rank and **three** reverse-slack guards
\[
                  f_8=9,\qquad s=0,\qquad \dim L_6=6,
                  \qquad e_t\notin E_8 ,
\]
where \(L_6\) is the true monomial reflected flag and \(t\)
is the original physical last stage. Then the actual fifth fit cannot have rank zero.
No single-step fifth hypothesis, ordering of the coefficient
field, or restriction on seed repetitions is necessary.
Neither positive fifth fit nor any other reverse-slack
branch is excluded here.

## 1. Earn the fit in the genuine terminal-zero band

The [rank-nine census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(b_t\ne0\), \(c_t=1\), \(d_t=0\), \(\dim E_8=18\),
and
\[
 (E_8^\perp)_{t=0}=L_6=dK[Y]_{\le5}(y),\qquad
                           \#\{y_i:d_i\ne0\}\ge7.             \tag{1}
\]
In particular the degree-five signed band is **not** the whole
annihilator. The equality in (1) uses the actual nonliteral
terminal: the terminal restriction on the seven-dimensional
\(E_8^\perp\) is nonzero, and its six-dimensional kernel contains
\(L_6\).

For \(w\in F_5\) the actual rows \(dw,ybw,y^2bw\) annihilate
\(E_8\) at size at most sixteen, and they vanish at \(t\).
E.g. in the first row tested on \(v\in E_8\), the \(N(yb)\)
term pairs as \(b^{\mathsf T}Y A(w\odot v)\),
where \(Y=\operatorname{diag}(y)\); the weighted products
have grade at most \(5+8+1+1=15\) and are pure.
The other \(d\)-term and the two ordinary monomial masks
cost no more. Thus (1) gives
\[
      dw=dQ(y),\qquad ybw=dP(y),\qquad y^2bw=d\widetilde P(y)
                         \quad(\deg Q,\deg P,\deg\widetilde P\le5).
\]
On the at least seven distinct actual seed labels,
\(\widetilde P=YP\) as values, so the degree-six comparison
gives the polynomial identity and \(\deg P\le4\).
This earns the genuine degree-five/four fit here.
If its first polynomial space has rank zero, then \(Q=0\)
for each \(w\). The vanishing of \(w\) at every seed then
also forces \(P=0\) by separation on those labels.
We may therefore assume \(dw=ybw=0\) on all of \(F_5\).

## 2. The compensated carrier has enough actual pure rank

Let \(o\) be the physical origin and let
\[
 G=\{i\notin\{o,t\}: d_i=0,\ y_i b_i=0\},\qquad
 \mathcal H=\operatorname{span}\{e_g-(b_g/b_t)e_t:g\in G\},
 \qquad h=|G|.
\]
We do **not** assert \(b_g=0\) or \(e_g\in E_8\).
The compensation puts precisely the zero-\(b\) columns
supported in \(G\cup\{t\}\) into \(\mathcal H\).
The pure origin anchor, ordinary zero \(b\)-mass, and
\(dw=ybw=0\) just proved put \(F_5\subseteq\mathcal H\).
Moreover \(C\mathcal H\subseteq\mathcal H\), since \(c_t=1\)
and \(b_g(c_g-1)=0\) on each of its original generators.

Every compensated generator pairs to zero with \(L_6\) by
support. Since \(L_6\) has codimension one in \(E_8^\perp\),
\(\mathcal H\cap E_8\) has dimension at least \(h-1\).
In fact this intersection lies in \(F_8\).
For \(v\) therein write its actual \(E_8\) model
\(v=w+p(c)\) with \(w\in F_8,\ \deg p\le8\).
The original origin gives \(p(0)=0\).
Every \(b^{\mathsf T} C^k v=0\), \(0\le k\le7\),
because each generator has exactly the same scalar
moments at \(g,t\) when \(b_g\ne0\), and contributes zero
otherwise. The corresponding pure moments of \(w\) vanish
at cost \(8+k+1\le16\). Ordinary scalar quadrature then
gives \(\int_0^1 X^k p(X)\,dX=0\) through \(k=7\).
Writing \(p=Xq\), the paid Cauchy Gram on \(q\) of degree
at most seven has entries \(1/(i+j+2)\), \(0\le i,j\le7\).
Its determinant is nonzero by the Cauchy formula (differences
are at most seven and denominators at most sixteen).
Therefore \(p=0\) and
\[
                              \dim(\mathcal H\cap F_8)\ge h-1. \tag{2}
\]

Strict pure growth gives \(f_6\le7,\ f_7\le8\) and paid fifth
rank gives \(f_5\ge5\). The
[paid outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
at grade five or six charges at least three from any
clock-invariant subspace. The requisite separation in those
grades uses the same anchored Cauchy test through size at
most twelve. Thus \(F_5\) is not invariant: otherwise
\(f_6\ge f_5+3\ge8\). Put \(V=F_5+CF_5\); it is in
\(\mathcal H\cap F_6\) and has rank at least six.
If its rank is at least seven it already supplies
seven dimensions in \(\mathcal H\cap F_7\).
If its rank is six it cannot be invariant, as that would
give \(f_7\ge6+3=9\). Then \(V+CV\) supplies the seventh
dimension. In both cases, with \(U=\mathcal H\cap F_7\),
\[
                                  \dim U\ge7.                  \tag{3}
\]
No equality in either \(F_5+CF_5\) or \(F_6+CF_6\)
and no one-rank advance assumption is used.

## 3. Apply the physical mask with the actual last row omitted

Write \(\mathcal G=\operatorname{span}\{e_g:g\in G\}\) for the
literal coordinate carrier and
\(\mathcal N=\{1,\ldots,25\}\setminus(G\cup\{t\})\).
Let \(\Pi\) be restriction to \(\mathcal N\).
Strictness at the **physical last column** gives \(Ae_t=0\),
so \(A\mathcal G=A\mathcal H\) in the original tableau,
independently of every \(b_g\). This is where compensation
is removed, not a claim that \(\mathcal G\subseteq F_8\).
Also \(AU\subseteq F_8\) by the unary grade law and
\(\mathcal H\cap F_8\subseteq\ker\Pi\) by its actual support.
Equations (2)–(3) give
\[
 \dim\Pi(F_8+A\mathcal G)
       \le f_8-\dim(\mathcal H\cap F_8)+h-\dim U
       \le 9-(h-1)+h-7=3.                                    \tag{4}
\]

All actual seed positions and the original origin belong to
\(\mathcal N\). Scan them and any other positions in
\(\mathcal N\) in physical order, choosing the first four
first-occurrence labels different from \(1\), at rows \(i_j\)
with \(a_j=y_{i_j}\). The seven-label supply in (1) suffices.
For \(W(Y)=(Y-1)\prod_{j=1}^3(Y-a_j)\) and \(\deg p\le3\),
the input \(f=Wp\) vanishes on all earlier \(\mathcal N\)
labels at each chosen receiver. The discarded terminal
is later than every receiver, so contributes nothing.
Thus all four reads of \(Af(y)\) are supplied by the
same \(A\)-image of the literal blind restriction of \(f(y)\).
The paid degree-seven forward primitive defect lies in
\(F_8\). Consequently all four-entry primitive columns
\(\bigl(\int_{a_j}^1 Wp\bigr)_{j=1}^4\) lie in the
three-dimensional image cap (4).

The [confluent receiver proof](../erk16-width25-zero-fifth-four-literal-receivers/README.md#2-chronological-masks-produce-four-independent-primitive-reads)
applies to these actual first occurrences: a kernel primitive
has degree at most eight but four double roots and one
additional simple root, and hence is zero.
The primitive map has rank four, contradicting (4).
This excludes the zero fit under the stated rank-nine
reverse guards, and nothing is inferred about the remaining
positive fit or the unrestricted width-25 tableau.
