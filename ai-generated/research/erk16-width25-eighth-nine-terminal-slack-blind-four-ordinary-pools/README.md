# Nonliteral terminal, eighth rank nine: rank-four five and ordinary six contrasts

Let an original strictly explicit 25-stage tableau have ordinary
rooted order sixteen over a field of characteristic zero or
characteristic \(103\). Write \(t,o\) for the original last and
first rows, \(c=A\mathbf1,\ C=\operatorname{diag}(c)\),
\(y=1-c,\ Y=\operatorname{diag}(y)\), \(N=A^T\),
\(s=Nb-yb\), and \(d=2N(yb)-y^2b\). Use true rooted grades
(size minus one). Suppose
\[
 f_8=9,\quad s=0,\quad \dim L_6=6,\quad e_t\notin E_8,\qquad
 |\{y_i:d_i\ne0\}|=7 .
\]
Let \(G=\{i\notin\{o,t\}:d_i=y_i b_i=0\}\), and let
\(\mathcal H\) be the terminal-compensated zero-\(b\)-mass carrier
on \(G\cup\{t\}\). Assume \(h=\dim\mathcal H=4\).
Then the actual quartic fit cannot have five numerical contrasts.
At six numerical contrasts the only possibility not excluded here
has nine nonzero \(yb\)-pools and a true contrast origin.
The latter is a separate physical argument, not included below.

## 1. Physical rank, distinctness and the genuine ports

The [terminal-band ingress](../erk16-width25-eighth-nine-terminal-band-positive-ingress/README.md)
and the [seven-fibre proof](../erk16-width25-eighth-nine-seven-label-fibre-kernel/README.md)
give \(f_5=5,f_6=6,f_7=7\), the true fifth affine pair
\((Q,P),(YQ,YP)\) with \(\deg(Q,P)\le(4,3)\), \(Q\ne0\),
and \((E_8^\perp)_{t=0}=dK[Y]_{\le5}(y)\).
Let \(M\) be the physical support of \(V=ybQ(y)-dP(y)\), and
\(J=\{i:d_i=0,\ y_i b_i\ne0\}\). Each \(M\)-row lies in \(J\);
the actual \(J\)-labels are pairwise distinct, and any \(J\)-row
at label \(y=1\) is the actual origin. This was earned using
the compensated axes rather than by assuming \(e_t\in E_8\).
The same proof shows
\[
 W=F_7+CF_7=F_8\cap\ker\Theta,\quad \dim W=8,\quad W|_J=0 ,
\]
where \(\Theta\) is the joint map of seven physical signed seed
fibres. The two genuine single clock advances give \(F_6=F_5+CF_5\)
and \(F_7=F_6+CF_6\). Therefore \(W\) has seed trace
\(Q(\alpha)p(\alpha)\) at each physical seed of label \(\alpha\),
with \(\deg p\le4\). Its seed kernel is contained in \(\mathcal H\):
all such columns are pure, hence vanish at the origin and have zero
\(b\)-mass, and all \(J\)-reads vanish. Thus the seed trace has
rank \(\min(5,r)\ge4\), where \(r\) counts the numerical seed labels
with \(Q\ne0\). There are at most three seed labels where \(Q=0\).

At least fourteen physical seeds are needed since each of the seven
signed \(d\)-pools is zero by the paid degree-six isolators. Each
true contrast has nonzero \(yb\)-pool at its label: its unique
nonseed contribution is nonzero, and any seed contributions on
that fibre sum to zero by the pointwise fit and its zero \(d\)-pool.
Every further nonzero \(yb\)-pool is at a root of \(Q\): the
pointwise seed fit pools to zero \(Q\)-times-mass, and any offseed
row outside contrast with \(yb\ne0\) has \(Q(y_i)=0\).
A further pool supported on seed only therefore occupies one of
the at most three seed roots. On all physical rows there must be
at least eight nonzero \(yb\)-pools, by testing the hull of any
putative at-most-seven pools against the nonsingular paid
weight-\(Y\) Cauchy Gram.

Let \(a,b_\ast\) be the latest and previous true reflected contrast
clocks. They are distinct nonzero clocks. The terminal-zero
transpose law of the ingress, applied to multipliers \(1,Y,Y-a\),
gives the three genuine stops
\[
 I_{0,a}(YQ)=I_{0,a}(Y^2Q)=I_{0,b_\ast}(Y(Y-a)Q)=0 .          \tag{1}
\]
The associated signed contrast tests of degree at most ten
give \(\sum_i R(y_i)V_i=I_{0,1}(YQR)\), paid separately by
\(\deg Q\le4,\ \deg P\le3\). These inputs do not assert a full
grade-eight annihilator or a literal terminal.

## 2. Five contrasts: eight pools or either nine-pool arm

At five numerical contrasts there are exactly five physical
contrast rows. The count \(m+4+5+1_t\le25\) leaves \(m=14\) or
\(15\) physical seed rows. At \(m=15\) all rows are accounted for;
at \(m=14\) there is only one spare row. Thus the pool count is
eight or nine: besides the five contrast pools, at most three
are seed-only and at most one more has a genuine extra offseed
\(yb\) contributor. A dead unassigned physical origin uses that
same spare but contributes no pool.

At eight pools their monic hull is \(J_8+\mu J_7\) for weight
\(Y\), by its seven paid moments through power six. The three
noncontrast pool labels are three distinct roots of \(Q\). With
the three stops (1), these are precisely the scalar hypotheses of
the [eight-pool test at \(103\)](../erk16-width25-seven-seeds-rank-four-five-dead-origin-103/README.md)
and its [characteristic-zero lift](../erk16-width25-seven-seeds-rank-four-five-dead-origin-charzero/README.md).
No dead-origin hypothesis belongs to that scalar test.

At nine pools the extra offseed live root is necessary, so there
is no spare separate dead origin. The four distinct noncontrast
pool labels are the four roots of \(Q\). If \(Q(1)\ne0\), the
physical origin cannot be seed (a pure origin read is zero) and
cannot be that extra offcontrast live row (its \(Q\)-read is
zero). It therefore is the physical true contrast at label \(1\).
The nine-pool hull is proportional to \((Y-1)QZ_4\), where \(Z_4\)
is on the four other contrast labels, all outside \(0,1\).
The first six true weighted hull moments give
\(I_{0,1}(Y(1-Y)QZ_4Y^j)=0\) for \(j=0,\ldots,5\).
Both latest marks are internal. Together with (1) these are
exactly the [reverse-only \(103\) test](../erk16-width25-five-contrast-reverse-only-103/README.md)
and [its characteristic-zero version](../erk16-width25-five-contrast-reverse-only-charzero/README.md).

If \(Q(1)=0\), the four noncontrast pool labels are \(1\) and
three distinct internal labels \(z_1,z_2,z_3\). Put \(Q=(1-Y)L\);
all three internal labels divide \(L\). Remove the endpoint \(1\)
from the nine-pool hull to obtain the monic degree-eight beta
pencil \(F\in\operatorname{span}(J_6,J_7,YJ_7)\) for weight
\(Y(1-Y)\), by the first six paid beta moments.
For the scalar test only, pad the true five-label contrast hull by
\(Y-z_3\), obtaining \(Z_6\). This adds no physical stage or tap.
The two other missing roots still divide \(L\), and the five tests
\(I_{0,1}(Y(1-Y)L Z_6Y^j)=0\), \(j=0,\ldots,4\), follow from
the true contrast tests, since \(Z_6\) kills every real contrast.
They cost degree at most ten in the multiplier.

Here is the genuine first-forward determinant for that test.
Write \(U=F_5\cap\mathcal H=F_6\cap\mathcal H\), the rank-three
clock-invariant kernel of the single fifth advance from the
terminal-band ingress. If \(w\in F_5\) lifts \(Q,P\), the actual
\(YQ,YP\) lift differs from \(Yw\in F_6\) by an element of \(U\),
by its zero seed read and \(F_6|_J=0\).
Consequently \(Yw\in F_5\) and \(Y^2w\in F_6\).
Let \(\eta\) be the scalar of \(Y\) on \(\mathcal H/U\).
Subtract \(g\in\mathcal H\) with the blind values of \(Q(y)-w\).
The remaining column has support only on the contrasts and
possibly \(t\). At a possible extra live site the \(Q\)-read
and the pure read both vanish; at an outside physical origin
the same statement follows from \(Q(1)=0\) and pure anchoring.

For \(R=Y-\eta,\ Y(Y-\eta)\) we have \(R(Y)g\in U\).
Its advance lies in \(F_6\) and has zero first-contrast read.
The advance of the masked, supported column is zero there
by strictness. The difference between \(A(R(y)(Q(y)-w))\)
and the actual forward scalar primitive is in \(F_7\):
\(\deg RQ\le6\) and \(R(Y)w\in F_6\).
It also has zero read there. In reflected notation, for
\(x\) the actual first contrast and \(D_j(x)=I_{x,1}(Y^jQ)\),
the two equations are \(D_1=\eta D_0\), \(D_2=\eta D_1\).
Thus \(D_0D_2-D_1^2=0\) without division.
The two true latest labels, the distinct first one,
the two missing roots and the padded moment system feed the
[compact nine-pool scalar test](../erk16-width25-seven-seeds-rank-four-six-contrast-nine-pools-seed-origin/README.md).
This is exactly the scalar padding of the
[full-eighth five-contrast argument](../erk16-width25-seven-seeds-rank-four-five-contrast-dispatch/README.md)
with the physical inputs re-earned above. It does not require
a sixth physical contrast, foreign origin premise or literal
terminal. This proves the five-contrast claim in both domains.

## 3. Six contrasts with eight pools or a seed origin

The count \(14+4+6+1=25\) is exact. There are fourteen seed
rows, six distinct true contrasts, four blind rows and the
terminal. In particular the origin is seed or a true contrast,
and there is no extra \(yb\) contributor. The pool count is
eight or nine, with the extra two or three pools seed-only at
roots of \(Q\).

At eight pools, if \(1\) is in the pool hull, the hull is
\((Y-1)D\) with \(D\) the fixed monic degree-seven beta Jacobi
polynomial. The corresponding six-contrast grid and the three
paid reverse rows (1) are tested in the
[fixed-grid scalar proof](../erk16-width25-seven-seeds-eighth-trace-grid/README.md).
The true contrast hull tests through power four isolate
the unused factors, since the only possible endpoint terms
are killed by \(Y\) or by \(Q(1)Z_6(1)=0\). If \(1\) is not
among the output pools then the origin is seed and \(Q(1)=0\).
The hull is instead \(J_8+\mu J_7\) for weight \(Y\);
the two seed-only pool labels divide \(L=Q/(1-Y)\).
Equation (1), on the actual \(Q\), and this cubic factorization
are the exact remaining scalar input in the
[original six-contrast eight-pool exit](../erk16-width25-seven-seeds-rank-four-six-contrast-eight-pools/README.md).
Neither arithmetic case needs a forward leakage premise.

At nine pools with seed origin, \(Q(1)=0\); the three
noncontrast pools exhaust the possible three seed roots of
\(Q\), hence contain \(1\). The eight-node beta pencil at the
other labels contains the six actual contrasts and the two
distinct missing roots of \(L=Q/(1-Y)\). The actual six-label
hull \(Z_6\) (no padding now) gives the same five weighted
contrast moments, and the same two masks on the blind quotient
give \(D_0D_2-D_1^2=0\) at the original first contrast.
The two latest stopped reads in (1) are on the same original
fit. This again gives precisely the
[nine-pool seed-origin scalar exit](../erk16-width25-seven-seeds-rank-four-six-contrast-nine-pools-seed-origin/README.md)
in both domains.

These transfers leave only the **true contrast origin with
six contrasts and nine pools** in the stated \(h=4,n=7\)
nonliteral rank-six chart. No unrestricted numerical floor is
asserted, and no new Lean check is used.
