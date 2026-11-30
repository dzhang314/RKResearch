# The remaining ERK12 invariant-second unit phase has one binary top obstruction

**Result.** Consider the surviving four-coordinate unit branch of
the
[two-label minimum invariant-second chart](../erk12-nineteen-minimal-sixth-invariant-second-two-label-repair/README.md)
for real width nineteen and ordinary order twelve, \(f_5=5,f_6=6\),
\(r=2,f_4=4\). The unit part of \(\ell\) ends before the sole
nonunit pair ends. The tableau can be transformed at the same
width into a genuine aligned one with two different living,
literal inert unit endpoints and a nonzero second primitive
residual supported only on the original nonunit pair.
On the four unit support coordinates the genuine \(E_6\) phase
has either two twice-repeated amplitudes or four distinct
amplitudes. If \(g\) is its first varying grade, the only
additional low-factor product that can obstruct the
two-clock top repair is the grade-eleven binary product of
factor grades \(g,11-g\), with its high part a unary extension.
This is a reduction, not a complete exclusion or a change of
the **19–21** real interval.

Use grade equal to rooted size minus one, \(Y=I-C\), and
\(W=\operatorname{Ann}(E_6)\). In this precise residue
the true \(K=L_2\) consists of the two local pieces
\(u,w\) of \(\ell=bA-bY\), with \(u\) supported at unit
and \(w\) at a numerical clock \(x\ne1\).
The original unit support \(S\) has four physically
distinct coordinates, all with nonzero \(u\)-read,
and its actual \(E_6\) projection has rank two with
nonconstant reads. The nonunit part is a single
literal pair with opposite weights, by the
[local product theorem](../erk12-nineteen-minimal-sixth-invariant-second-product-fold/README.md).
In particular \(K^\perp\) on that nonunit fibre
is a product algebra. Write \(p=\max S\) and \(j\)
for the later member of the nonunit pair.
The true \(E_4\) image on \(S\) equals that of \(E_6\).

## 1. Literal chronology and an aligned tableau with two inert endpoints

The blocked unit \(T=S_K e_i\) is nonliteral and thus
of the form \(e_i+a e_p\) for its retained representative
\(i<p\), with \(a=-u_i/u_p\ne0\).
There are no other later retained unit representatives.
After \(i\) the only original physical rows are the
two omitted \(p,j\), and possibly one retained scored
nonunit row. If \(p>j\), then the original last row
is either \(p\) or that later scored nonunit row.
The first case contradicts nonzero \(\ell_p\) at a
literal unit terminal; in the second the terminal
is nonunit and \(\ell\)-silent (no support after \(p\)),
contrary to the original nonzero terminal weight
and \(\ell=-bY\) there. Therefore \(p<j\).

As in the
[two-label reordering proof](../erk12-nineteen-minimal-sixth-invariant-second-two-label-repair/README.md#2-put-the-nonunit-group-earlier-without-weakening-true-order),
make the actual strict change \(A\mapsto A+d u\) with
\(d=-Ae_p/u_p\). It clears that literal column.
Because \(AT=0\) and \(uT=0\), the actual \(i\)-column
is now zero too. Both stay zero if one adds a row
proportional to \(w\) at a living inert unit.
At least one of \(i,p\) is living since \(bT\ne0\).
Move such an inert stage to the literal end and add the
row \(-w/b_{\rm end}\). This is strict and changes only
grade-eleven pure unary factors: the two edit rows
annihilate original genuine \(E_9\), fixing all stage
vectors through grade ten, up to permutation.
The weighted changes at a unary top root are
\(-u-w\) on its original grade-ten child since
\(b d=-bA e_p/u_p=-1\).
The net change is zero by \(\ell E_{10}=0\).
All nonunary roots through grade eleven are unchanged.
Therefore this is an actual ordinary order-twelve tableau,
not a linear backward surrogate, and the new actual
\(bA-bY=0\).

If either \(i\) or \(p\) has zero ordinary weight,
it is now inert and can be deleted, giving prohibited
width eighteen. Otherwise move both to the final two
physical positions (neither serves as a donor).
The genuine second residual after the edits is
\[
                \ell'_2=bY A'-bY^2/2
                 =\ell_2+(bYd)u .
\]
The further edit at a unit row adds nothing to \(bYA'\).
At \(p\), the original
\((bY A)_p=(\ell_2)_p\); hence
\(bYd=-(\ell_2)_p/u_p\).
Since the original \(\ell_2\in K\), this removes precisely
its unit component. The resulting \(\ell'_2\) is therefore
a multiple of the nonunit contrast \(w\), up to permutation.
It cannot be zero: otherwise the original strict reversed
transpose \(N\) of \(A'\) would satisfy
\(N(b y)=y(b y)/2\) for its reversed clock \(y\).
The first nonzero \(by\)-read, necessarily at nonzero \(y\),
is forbidden by strictness. Thus \(by=0\), contradicting
its genuine sum \(1/2\). In particular the latest nonunit
scored stage is supported on that actual pair, by the same
first-read calculation applied to \(N(by)=y(by)/2+\ell'_2\).

## 2. Phase amplitudes and the exact remaining root shape

Choose an actual vector \(s\in E_g\) with nonconstant
restriction to \(S\), for the smallest actual grade \(g\).
The local \(E_4=E_6\) image gives \(g\le4\);
grades zero and one are constant on a numerical fibre,
so \(g\ge2\).
Write \(s_k\) for the four real amplitudes on \(S\).
The actual local \(E_6\) phase is \(\operatorname{span}(1,s)\).
The genuine \(u\)-moment tests kill \(1,s,s^2\);
the square is a true grade-\(2g\) product, at most eight.
If there are at most three different \(s\)-values,
Vandermonde makes the \(u\)-pool at each value zero.
Every value then needs at least two individual sites.
By nonconstancy and four sites it follows that there
are exactly two amplitudes, each repeated twice.
Otherwise all four amplitudes are distinct.
In that case \(g=4\): if \(g\le3\), true \(s^3\) would
be paid to \(K\) at grade at most nine and four distinct
amplitudes would force \(u=0\).

The numerical row \(\tau=u\odot s\), supported on \(S\),
annihilates the true \(E_6\) because it kills both
\(1,s\). Its independence from \(u\) is by nonconstancy
and full original \(u\)-support on \(S\). The localized
\(W\)-room on the unit fibre has rank two, so these
two rows span its actual local part.
The nonliteral blocked marker has nonzero \(\tau T\)
because its true \(\sigma\)-read is nonzero modulo \(L_5\);
the localized \(W\)-row independent of \(u\) is a
nonzero multiple of the accessory modulo genuine \(L_5\).
Thus \(s_i\ne s_p\), since \(uT=0\) and
\(\tau T=u_i(s_i-s_p)\).
Their different phase reads through the actual \(E_6\)
survive the aligned edits, which preserve all actual
stage vectors through grade ten.

In addition \(\tau\) annihilates actual \(E_{10-g}\).
For each vector \(v\) of that grade the pointwise
product \(s\odot v\) is genuine through grade ten.
The actual \(\ell\) kills it; the nonunit part \(w\)
separately kills it since both factors are through
grade nine and the nonunit local comparison is an
algebra. Their difference is \(\tau v=0\).
Consequently local phase values remain in
\(\operatorname{span}(1,s)\) through grade \(10-g\),
the common kernel of the two independent unit rows.
These claims remain true after the aligned edits.

For a grade-eleven root with all factors of grades
at most nine, consider its extra \(u\)-read.
If all factors are through \(10-g\), they are affine
in \(s\) on the four sites. At two amplitudes, every
product of such affine phases again evaluates as an
affine phase. At four amplitudes \(g=4\), so there
are at most two varying factors and \(u\) kills the
resulting quadratic. If a higher factor occurs,
it is unique (its grade is at least \(11-g\)).
Unless the remaining factors include a varying
factor they are constant and \(u\) still kills the
product by the true \(E_9\) cut. For a varying factor
the full grade budget forces exactly the two factors
of grades \(g,11-g\). The extra read is the former's
\(s\)-coefficient times \(\tau\) on the higher factor.
No other low-factor product is missing from the
ordinary top-root repair.

At grade \(h=11-g\), nonunary stage values are still
affine on the four sites: their factors are through
\(h-1=10-g\), and either there are two amplitudes or
there can be at most one varying factor because
\(h=7<2g\) in the four-amplitude case. Thus any new
\(\tau\)-read at grade \(h\) is an actual unary
advance \(A\Phi(v)\) of its grade-\((h-1)\) child.
If this additional read also always vanishes, the
whole paid root-product premise of the
[two-label repair](../erk12-nineteen-minimal-sixth-invariant-second-two-label-repair/README.md)
holds, and the branch is already excluded.
Otherwise this is a genuinely missing binary top-root
condition, independent of the scalar clock-mixed root.

[VariableUnitPhase.lean](VariableUnitPhase.lean)
checks the actual degree split, phase Vandermonde cost,
and exact algebraic cancellations on stock Lean.
The root and chronology deductions are written.
