# Literal terminal rank nine: when the extra backward row cannot spoil the fit

Let an original strictly explicit width-25 tableau have ordinary
rooted order sixteen over a field with \(16!\ne0\). Grades equal
rooted size minus one. Use \(c=A\mathbf1,\ y=1-c,\ N=A^T\), with
diagonal clock marks \(C,Y\). Suppose \(f_8=9\), \(e_t\in E_8\),
\(s=Nb-yb=0\), and the original \(d=2N(yb)-y^2b\) has at least
seven distinct numerical seed labels. Write
\[
 D_6=dK[Y]_{\le5}(y),\qquad E_8^\perp=D_6+K\ell,
 \qquad S_0=\{i:d_i=0\},\quad J=\{i\in S_0:y_i b_i\ne0\}.
\]
The extra offseed restriction \(\ell|_{S_0}\) is well-defined up
to nonzero scaling. Assume it is nonzero and is **not supported
on a single numerical clock wholly inside \(J\)**. This includes
an extra row with a nonzero \(S_0\setminus J\) entry, or one
whose \(J\)-support meets at least two different clocks.

Then the actual fifth polynomial fits of degrees \((5,4)\) hold,
their rank is positive, and \(F_7\) vanishes at every \(J\)-site
and at \(t\). If in addition \(\dim L_6=6\) **or**
\(\ell|_J=0\), the fits have rank two with the actual affine
quartic/tertiary base pair, at least five numerical true contrasts,
and the genuine reverse ports on all such sites. These are
structural results, not yet an exclusion of a positive fit.
The seed-only and one-live-clock extra rows are not covered.

## 1. The actual fifth fit without a terminal-zero kernel

The [rank-nine census](../erk16-width25-eighth-nine-backward-census/README.md)
gives the nonzero physical terminal mass, \(y_t=d_t=0\),
\(\dim E_8^\perp=7\), and \(D_6\subseteq L_6\).
The latter has rank six on the stated seed labels.
Because \(e_t\in E_8\), evaluation at \(t\) cannot remove the
extra annihilator direction. Instead the
[paid literal double jump](../erk-written-even-literal-all-fields/README.md)
gives \(f_8\ge f_7+2\) on the original terminal, from which
\(f_5=5,f_6=6,f_7=7\) follow by strict pure growth and the paid
fifth surplus. The [paid outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
gives the true clock inclusions as equalities
\(F_6=F_5+CF_5,\ F_7=F_6+CF_6\) at these two one-rank steps.

For \(w\in F_5\), the actual three products \(dw,ybw,y^2bw\)
are rows in \(E_8^\perp\) at costs \(5+8+3=16\),
\(5+8+2=15\), \(5+8+3=16\), as in the
[paid product calculation](../erk16-width25-eighth-nine-compensated-zero-fit/README.md).
The first has zero offseed restriction, so belongs to \(D_6\).
The other two offseed restrictions lie in \(K\ell|_{S_0}\)
and are related by multiplication by \(y\). If \(\ell\) has
an offseed entry outside \(J\), the \(ybw\) restriction is
zero there and must be zero everywhere offseed. Otherwise
the restriction of \(\ell\) meets two different \(J\)-clocks;
it and its \(y\)-multiple are independent, so a nonzero
restriction of \(ybw\) would make these two paid rows leave
the same one-dimensional offseed line. This is impossible.
Thus both ordinary products belong to \(D_6\) as well.

Comparing \(ybw=dP(y)\) and \(y^2bw=d\widetilde P(y)\) on at
least seven seed labels gives the degree-at-most-six polynomial
identity \(\widetilde P=YP\), hence \(\deg P\le4\); the first
fit is \(dw=dQ(y)\), \(\deg Q\le5\). This also proves the
individual \(F_5\) reads zero on \(J\), and the two clock
advances propagate the same property through \(F_7\).
The claimed terminal read follows by pairing the literal
\(e_t\) against \(F_7\) at size at most sixteen and \(b_t\ne0\).

For the null case, let \(G=S_0\setminus(J\cup\{o,t\})\), and
\(\mathcal H\) be the zero-mass carrier on \(G\cup\{t\}\), with
\(h=\dim\mathcal H=|G|\). It is clock-invariant: each
\(e_g-(b_g/b_t)e_t\) is an eigenvector as \(y_g b_g=0\).
If \(Q=0\) for all fits, then \(P=0\) on all seeds, hence the
first pure anchor, the zero \(J\)-reads and zero mass put
\(F_5\subseteq\mathcal H\). The two single advances put
\(F_7\subseteq\mathcal H\). The carrier annihilates the first
six rows of \(D_6\), so \(\dim(\mathcal H\cap E_8)\ge h-1\);
its scalar model is zero by the anchored paid weighted
Cauchy test (its first eight ordinary probes all vanish).
Thus this is also a lower bound on \(\dim(\mathcal H\cap F_8)\).

Project off \(G\cup\{t\}\). Since \(Ae_t=0\), the image of
the literal \(G\)-carrier equals \(A\mathcal H\). Also
\(AF_7\subseteq F_8\). The projected dimension of
\(F_8+A\mathcal H\) is at most \(9-(h-1)+h-7=3\).
The [four literal first-occurrence test](../erk16-width25-zero-fifth-four-literal-receivers/README.md)
contradicts this: retain the first four nonanchor off-carrier
labels, available among the seven seed labels; a primitive
of the anchor-and-first-three-root hull times a cubic
would have four double roots and the anchor as a fifth
simple root if all its four first-occurrence reads were zero.
Its degree is at most eight; the primitive map is therefore
injective on the four-dimensional polynomial space and its
reads cannot fit the projected rank-three cap. This excludes
zero fit without making any assertion about all of \(\ell\)'s
support on the carrier.

## 2. Earn the ports before applying the affine rank argument

If \(\dim L_6=6\), then \(L_6=D_6\). If instead \(\ell|_J=0\),
every row in \(L_6\subseteq E_8^\perp=D_6+K\ell\) is zero on \(J\).
In either case the genuine transpose primitive discrepancy
for \(bD(y)\) belongs to \(L_6\) for \(\deg D\le6\), by the
[monomial reverse law](../erk16-paid-physical-weak-ingress/README.md).
Also \(N(dM(y))\in L_6\) for \(\deg M\le4\):
\(d\in L_1\), the clock marks increase its flag index by
one, and \(N\) increases it by one more. This proof uses the
true flag recursion, not the terminal-zero part of the
annihilator.

For any genuine seed relation \(ybQ(y)=dP(y)\) on the seeds,
the polynomial contrast \(V=ybQ(y)-dP(y)\) is supported
inside \(J\). The two discrepancies just proved give
\[
 (N(R(y)V))_i=b_i I_{0,y_i}(YRQ)
 \quad(i\in J,\ \deg(YRQ)\le6,\ \deg(RP)\le4).
\]
Ordinary contrast moments follow at their original independent
costs \(\deg Q+\deg R\le14,\ \deg P+\deg R\le13\).
Thus in particular the scalar degree-\((3,2)\) cubic exit
and degree-\((4,3)\) weak-four veto used in the
[terminal-band fit argument](../erk16-width25-eighth-nine-terminal-band-positive-ingress/README.md)
have their exact inputs on the literal tableau as well.
Their receiver is always in \(J\), even for a polynomial
pair that is not a pure lift. No assertion about other
offseed transpose reads is needed.

Let \(\mathcal Q\) be the rank-\(r\) first-fit space at grade
five. Its second fit is unique since \(P\) is determined on
the seed labels, and its kernel is \(F_5\cap\mathcal H\).
The true seed trace at \(F_6=F_5+CF_5\) is
\(\mathcal Q+Y\mathcal Q\), of rank \(r+1\): the top clock
mark increases the polynomial degree, evaluations through
six are separated, and the actual \(F_6\)-step has rank one.
The seed kernel at \(F_6\) equals the kernel at \(F_5\) by
dimension and is invariant by the clock marks. The paid
outgoing gain from this common kernel requires
\(f_5-r+3\le f_6\), so \(r\ge2\).
Every element of \(\mathcal Q\) below its largest degree
has its \(Y\)-mark in \(\mathcal Q\), because the unique
additional polynomial direction has strictly larger
degree. Start with a smallest-degree polynomial to
get a basis of consecutive multiples; any remaining member
of \(\mathcal Q\) would reduce to a smaller-degree nonzero
element by cancellation. For each step separately,
its partner is the \(Y\)-mark of the preceding partner
by comparison through degree five on the seed labels.
If \(r\ge3\), the lowest pair would have degree at most
\((3,2)\), impossible. Thus \(r=2\) and the actual base
\((Q,P)\) and its mark have base degree at most \((4,3)\).
The paid weak-four veto gives at least five numerical
contrasts. This does not require \(L_6=E_8^\perp\).

The actual fourth fit is on the base line: the clock
refunds give bounds \((4,3)\) in \(F_4\) and \((3,2)\) in
\(F_3\); at least one base degree saturates by the cubic
veto. Write \(U=F_5\cap\mathcal H=F_6\cap\mathcal H\),
rank three and invariant. Thus \(F_3\subseteq U\).
If \(f_4=3\), \(f_3=2\), and either invariant \(F_3\) charges
two outgoing ranks or \(F_4=F_3+CF_3=U\) charges two incoming
ranks. Both contradict the single step. Hence \(f_4=4\),
and \(F_4=U+Kw\) with an actual fourth lift \(w\) of \((Q,P)\).

## 3. Exact seven labels: all live nonunit offseed clocks are distinct

Suppose there are exactly seven seed labels. For their fully
physical signed fibre map \(\Theta\), all seven rows annihilate
\(E_7\) by paid degree-six interpolation, and their scalar
pools are zero. Their span meets \(E_8^\perp\) in exactly
six dimensions, since it contains \(D_6\) and the extra
\(\ell\) has an offseed read. Thus \(\Theta\) has rank one
on \(F_8\), and \(F_8\cap\ker\Theta\) has rank eight.
The actual \(F_7+CF_7\) has that rank: it lies inside the
fibre kernel by the scalar mark per fibre, gains at least
one by the paid outgoing gain, and already contains the
rank-seven \(F_7\). Consequently
\[
             W=F_7+CF_7=F_8\cap\ker\Theta,\qquad W|_J=0 .
\]
For any column \(z\) supported on \(S_0\) and satisfying
\(\ell(z)=0\), \(z\in E_8\) by the explicit annihilator.
Its scalar/pure decomposition has pure part in \(W\):
both \(z\) and its scalar model lie in \(\ker\Theta\).
Thus this scalar model equals \(z_i\) at every \(J\)-site,
and at \(o\) it equals \(z_o\) by the pure anchor.

If two different \(J\)-sites had the same clock, their
coordinate difference would therefore vanish on the whole
hyperplane \(\ker(\ell|_{S_0})\). It would be proportional to
the extra restriction, which would then be supported on one
clock wholly in \(J\), contrary to the hypothesis. This shows
strict physical distinctness of the \(J\)-clocks. If a
nonorigin \(i\in J\) has forward clock zero, the same argument
compares \(z_i\) with \(z_o\). A seed origin gives \(z_o=0\),
forcing the extra restriction to be supported only on \(i\),
which is forbidden. If \(o\in J\), distinctness excludes
the collision. The remaining possibility is the genuinely
dead original origin \(d_o=b_o=0\), when
\(\ell|_{S_0}\) must be proportional to the two-coordinate
form \(z\mapsto z_i-z_o\). This argument does not silently
replace numerical zero by the physical origin.
