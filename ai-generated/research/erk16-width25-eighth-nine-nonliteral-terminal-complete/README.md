# A zero first seed forces the literal terminal at eighth rank nine

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field of characteristic
zero or characteristic \(103\). Use original pure and full
spaces \(F_j,E_j\) in rooted grade \(j\), tree size minus one.
With \(c=A\mathbf1,\ y=1-c,\ N=A^T\), define the true first
and second reflected seeds \(s=Nb-yb\) and \(d=2N(yb)-y^2b\).
If \(f_8=\dim F_8=9\) and \(s=0\), then the original last axis
satisfies
\[
                                e_t\in E_8 .
\]
In particular, the entire **nonliteral terminal** arm at zero
first seed is excluded in those two domains. Neither literal
terminal arm is excluded here; this is not a new numerical
stage bound or an end-to-end Lean theorem.

## 1. Earn the band before measuring the fits

Suppose \(e_t\notin E_8\). The
[rank-nine census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(b_t\ne0,\ y_t=d_t=0,\ \dim E_8^\perp=7\).
The actual monomial flag \(L_6\) is in \(E_8^\perp\), has rank
at least six, and every row in it is terminal-zero because
\(s_t=d_t=0\) and \(N\) and multiplication by \(y\) preserve
that condition at the physical final row. Evaluation at \(t\)
is a nonzero functional on \(E_8^\perp\) by nonliterality.
Its kernel has rank six. It follows that \(\dim L_6=6\) and
\[
           (E_8^\perp)_{t=0}=L_6=dK[Y]_{\le5}(y).
\]
The last equality and at least seven distinct quadratic seed
labels are the rank-six part of the cited census. No equality
of this band with the full \(E_8^\perp\) is claimed.

Let \(n\) count the numerical \(d\)-labels and \(m\) the physical
nonzero \(d\)-rows. The paid signed seed tests through degree
thirteen imply individually zero \(d\)-pools if \(n\le14\),
by the degree-\((n-1)\) Lagrange isolators. Hence \(m\ge14\);
if \(n\ge8\), then \(m\ge15\), and \(m=15\) in the latter case
forces \(n=15\) with all seed labels physically singleton.

The [compensated zero-fit proof](../erk16-width25-eighth-nine-compensated-zero-fit/README.md)
excludes true fifth fit zero. The
[positive fit ingress](../erk16-width25-eighth-nine-terminal-band-positive-ingress/README.md)
earns fifth fit rank one or two. There is no assumed fifth
fit, numerical collapse, or visibility at an individual
offseed axis in this dispatch.

## 2. Rank one and the saturated rank-two arms

If the fifth fit has rank one, the positive ingress earns
\((f_5,f_6,f_7)=(5,7,8)\) and \(n\ge8\). At \(m\ge16\) use the
[many-seed rank-one scalar transfers](../erk16-width25-eighth-nine-many-seed-rank-one/README.md).
At \(m=15\) the preceding physical/census argument gives fifteen
singleton seed labels, so the
[original sixth-fit exit](../erk16-width25-eighth-nine-fifteen-sixth-fit/README.md)
applies with \(f_6=7,f_7=8\). These exhaust rank one in the
two stated domains.

At rank two the ingress supplies the actual quartic/tertiary
base pair \((Q,P)\) and its \(Y\)-multiple. Its true contrast
has at least five different numerical labels, and its physical
support is disjoint from the seed, original compensated
nonorigin blind coordinates, and terminal.
Let \(h\) be the compensated blind rank. The fit kernel
has rank \(f_5-2\) inside that carrier, so \(h\ge3\);
the exact physical count gives \(m+h\le19\).
At equality the
[saturated reverse-only exit](../erk16-width25-eighth-nine-saturated-reverse-only/README.md)
applies in characteristic zero and \(103\) for either original
origin type and either partner, irrespective of the repeats
among the seed labels. Thus we may assume \(m+h\le18\).

## 3. Exhaust the actual nonsaturated counts

Since \(m\ge14\), only \(h=3,4\) remain. The
[original blind-rank-three exclusion](../erk16-width25-eighth-nine-terminal-slack-blind-three/README.md)
covers the whole \(h=3\) branch, including the exceptional
physical origin and any allowed contrast repeats.

If \(h=4\), we must have \(m=14,n=7\). There are five or six
numerical true contrasts, by the same disjoint count. The
[ordinary blind-rank-four transfers](../erk16-width25-eighth-nine-terminal-slack-blind-four-ordinary-pools/README.md)
exclude all five-contrast possibilities, and all six-contrast
ones except nine \(yb\)-pools with the actual origin a true
contrast. Their pool count is part of the original proof,
not a generic assumption about six contrasts. That last
physical case is the
[cancelled-unit-pool exit](../erk16-width25-eighth-nine-terminal-slack-unit-cancelled/README.md):
the true grade-twelve pairing forces cancellation of the
original unit-clock \(b\)-pool, which pays the extra ordinary
moments for the opposite Jacobi pencil; the pinned exact
scalar check then contradicts the original last two marks.
This exhausts the nonliteral terminal branch.

## Remaining disjoint width-25 strata

For characteristic zero or \(103\), the separate
[maximal eighth-rank dispatch](../erk16-width25-full-eighth-complete/README.md)
closes \(f_8=10\); the basic paid midpoint bounds leave
only \(f_8=9\). In the zero-first-seed branch, the present
proof leaves \(e_t\in E_8\) with either reverse flag rank
six (one extra terminal-zero annihilator row) or reverse
flag rank seven (the full terminal-zero flag). Neither
extra direction is classified by the present join. The
nonzero-first-seed branch is separate. Over ordered fields
the [many-label first-seed dispatch](../erk16-width25-eighth-nine-first-seed-ordered-complete/README.md)
leaves one or two numerical first-seed labels; its ordered
hypotheses are not applied to all characteristic-zero or
characteristic-\(103\) fields.
