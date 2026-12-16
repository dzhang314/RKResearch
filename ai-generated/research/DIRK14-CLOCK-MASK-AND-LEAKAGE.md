# Shared receiver and zero-weight bounds for DIRK14

The first result applies to real width-20 DIRK at word order 14, and controls when a weight-null clock eigenvector can first produce a nonzero primitive. The second uses ordinary rooted order 14 to constrain the number of zero weights sharing a clock. Neither uses the monomial advancing plane, a sign condition, or a specified number of zero diagonals. Neither excludes width 20.

## Receiver cutoff for a column at one clock

**Result.** Let a real width-20 DIRK
tableau have word order fourteen. Suppose \(0\ne u\in E_7^+\cap\ker B\)
and \(Cu=c_*u\). For any scalar \(a\), if \(z=(A-aI)u\ne0\), its first
nonzero row is at most twelve; if \(u\in F_6^+\), it is at most eleven.
There is no restriction on the number of zero weights or the
position of \(\operatorname{supp}u\) relative to that first row.
In particular every dead axis already in \(E_7^+\) first has a
later use by twelve, and every sixth-pure dead axis by eleven.
The argument reuses the scalar certificates of the published
[one-axis proof](DIRK14-FIRST-RECEIVER-BOUND.md).

### The witness without a stage deletion

Use the tight middle seams and both full eleventh spaces, valid
under word order fourteen. The hypotheses give \(u\perp E_6^-\):
the pure part follows from the seam, the polynomial part from
\(Bu=0\). If \(u\in F_6^+\), then \(u\perp E_7^-\).
Consequently \(z\perp E_5^-\), or \(z\perp E_6^-\) in the
sixth-pure case. Full suffix ranks give \(h\le14\), or \(h\le13\),
respectively, for its first nonzero row.

If no \(U\in E_k^+\) agrees with \(u\) through \(h\), take a row
\(v^T\) supported through \(h\) with \(v^TE_k^+=0\) and
\(v^Tu=-1\). Put \(A'=A+zv^T\). This is triangular because \(z\)
starts at \(h\), preserves the clocks because \(v^T\mathbf1=0\),
and has \(A'u=au\). In the nonpure case take \(k=6\). In any word
expansion the rightmost marked primitive needs an original child
of grade at least seven. So the exterior of the leftmost mark
has grade at most \(13-1-7=5\), and its reflected row kills \(z\).
All changed word terms vanish. In the sixth-pure case the same
reasoning with \(k=5\) uses child grade at least six and exterior
at most six. More sharply, if \(d\le6\) is the least pure grade
of \(u\), take \(k=d-1\): the exterior grade is at most \(12-d\)
and \(z\) is pure at grade at most \(d+1\), still a paid zero.
In each case the edited tableau would have word order fourteen.
But the common \(A',C\) eigenline would kill every reflected
word since \(b^Tu=0\), contrary to full \(E_{11}^-\).
Thus the indicated witnesses exist. No cropping and no ordinary
rooted-order claim for an edited tableau are needed.

### Checks on the twelve cutoff

Assume \(h\ge13\) and let \(S=13{:}20\), \(w=U-u\),
\(V=AU-au=Aw+z\). The actual \(w,Cw,V,e_{20}\) are in supported
\(E_7^+\), using \(Cw=CU-c_*u\). The first two needed time
facts are \(w_h=0\), \(V_h=z_h\ne0\). The model \(G\) of \(U\)
is nonzero: if not then \(w\perp E_6^-\) on at most seven
sites, so \(w=0\). In the nonpure branch this is impossible.
In the other branch this puts \(u\) in \(F_5^+\), so
\(z\perp E_7^-\) and fullness on the eight sites forces \(z=0\).

Both scalar transfers in the one-axis proof are the same,
because the \(u\) correction has zero weighted reads. They
give five effective labels by Hermite interpolation. In the
nonpure branch the only changed rank argument is when the
restricted sixth pure reflected rank is four. A nonzero sixth
pure reflected \(\lambda\) vanishes on \(S\). The rows
\(\lambda,C\lambda,A^T\lambda\) vanish on \(S\) and annihilate
\(u\), the primitive because \(Au=au+z\). They give at least
two early directions, since an invariant line would violate
full \(E_{11}^+\). Meanwhile \(F_6^-+CF_6^-\) annihilates \(u\)
and has restricted rank at least five by the five-label
noninvariance test. The resulting seven rows exhaust \(F_7^-\)
inside \(u^\perp\). The polynomial rows also kill \(u\), so
\(u\in F_6^+\), contrary to the branch. The restricted rank
is therefore five and \(Cw\in\operatorname{span}(w,e_{20})\)
by its \(h\)-read in the supported basis \(w,V,e_{20}\).

In the sixth-pure branch the published clock-square argument
is unchanged: use \(C^2w=C^2U-c_*^2u\) and \(Aw\), with the
latter supported after \(h\). This gives the same single
effective nonterminal clock. The formal \(T_i\) spaces then
have exactly the two vanishing conditions of the original
scalar proof (reflected zero and that nonterminal clock).
Its \(T_3\) vanishing, rank ledger, and the five-column
\(T_6\) minor finish the contradiction. None uses the shape
of \(u\) or how many of its coordinates are dead.

### Checks on the eleven cutoff

For sixth-pure \(u\), suppose \(h=12\) and use the least-grade
\(d-1\) witness with \(S=12{:}20\). Then
\(w,Cw,C^2w,V,CV,AV,e_{20},z\) are in supported \(E_7^+\);
the restricted sixth pure reflected rank is at least four,
and \(z\) is a nonzero pure. Thus at most four independent
model directions are available. The first six models are
\(G,xG,x^2G,JG,xJG,J^2G\). Here \(G(0)=0\) since \(u\) is
pure at the literal forward origin. The rank comparison
against the seven-power terminal model in the published
pure-axis corollary excludes \(G\) with at least two powers.
If \(G=0\), then \(w\) is a sixth pure supported on the last
eight sites, which contradicts minimality by the full
reflected seventh restriction.

For a monomial \(G\), \(z\perp E_6^-\) gives \(r_6(S)\le8\)
and hence \(r_4(S)\le6\); the pure fourth rank is at least
two. There is a nonzero formal \(P\in T_4\) vanishing at
reflected zero. Pair \(w\) with the corresponding fourth
pure marked by \(Q(y)=P(y)/y\). The paid scalar residual is
a nonzero multiple of
\(\int_0^1 x^k(1-x)Q(1-x)^2\,dx\), contradiction.
This uses precisely the original grade and denominator
guards, not a new arithmetic check.

## Sixth pure eigenspaces and output-dead clock masks

**Result.** In a real ordinary width-20
DIRK tableau of order fourteen, either directional sixth pure space
has at most three dimensions on one numerical clock. This gives at
most **eight zero weights at any one clock**, even with other zero
weights elsewhere, and at most **seven total** if all zero weights
share one clock. In the eight-at-one-clock case, every sixth forward
pure vanishes at each live stage at that clock. No diagonal count,
sign, distinctness, or advancing-model hypothesis is used.

Write \(B=\operatorname{diag}b\), \(Z\) for the coordinate space of
all zero weights, and \(Z_\lambda\) for its single-clock subspace.
Let \(z,z_\lambda\) be their dimensions, and let
\(h=\dim(F_6^+\cap Z)\), \(h_\lambda=\dim(F_6^+\cap Z_\lambda)\).
The tight seams give \(f_6^\pm=5,\ f_7^\pm=7\) and
\((F_7^-)^\perp=E_6^+\oplus\mathbb R e_{20}\).
Use the ordinary product for \(BF_6^+\subset F_6^-\), image
rank \(5-h\). No general seventh masked equality is assumed.

### The shared single-clock cap

Use either chronological clock \(X\), primitive \(N\), seed \(g\)
and output functional \(L\) in the corresponding word flag:
forward \(C,A,\mathbf1,b^T\), or reversed \(I-C,A^T,b\) and
coordinate summation. Sixth pures are killed by \(L\), and the
actual primitive discrepancies for degree-at-most-six inputs are
seventh pures.

The sixth whole space cannot be clock invariant, by the published
three-detector argument in
[the localized cubic proof](DIRK14-LAST-WEIGHTED-LOCAL-CUBIC.md).
Here is the global input to that argument. There are at least
three nonzero clock labels with nonzero aggregate of \(Lg\):
otherwise integrate \(x\) times the square of the at-most-two-label
hull. If the sixth space \(U\) were invariant, each such clock
block is detected because every block of \(U\) is killed by \(L\).
Take the first three nonzero detected labels \(a,b,c\) in the
relevant chronology, each at the first prefix where its seed block
cannot be matched by \(U\). Choose a corresponding block read
supported through that time, killing \(U\) and reading its seed
block as one.

For \(P=x(x-a)(x-b)(x-c)Q\), \(\deg Q\le2\), the input
\(P(X)g\) matches an element \(u\in U\) through the third
detection: the detected blocks and the origin vanish and
all other blocks are undetected. Hence the seventh pure
\(N(P(X)g)-(JP)(X)g-Nu\) is read as
\(-JP(a),-JP(b),-JP(c)\) at those detections, by causality.
These give three independent quotient directions, since a zero
primitive would have four double roots \(0,a,b,c\) in degree
at most seven. The sixth-to-seventh increase is only two.

Now let \(K\) be a sixth pure subspace supported at just one
clock \(\lambda\). Rank five would make the whole space invariant.
If it had rank four, write the sixth space as \(K+\mathbb R v\).
Then \(Xv\) is outside the sixth space and \(XK\subset K\).
As \(X F_5\subset F_6\), this forces \(F_5\subset K\).
Take the first stage with nonzero seed entry and nonzero clock
\(c\ne\lambda\), which exists by the scalar moments. The input
\(P(X)g\) for \(P=x(x-c)(x-\lambda)^2\) is zero through that
stage by the clock inventory; so is its actual primitive by
causality. Its true fifth pure discrepancy also has a zero read
there because \(F_5\subset K\). Hence \(g_i JP(c)=0\).
This is impossible: \(JP(c)\) has a fixed strict sign up to the
orientation of the interval with endpoints \(0,c\). Therefore
\(\dim K\le3\). In the reflected direction detection is by a
nonzero seed entry, so zero output weights cause no extra case.

### Rank on an arbitrary dead mask

For any coordinate set \(D\) of zero weights, let \(Z_D\) be its
axis space and \(h_D=\dim(F_6^+\cap Z_D)\). Then
\[
                    \operatorname{rank}(F_7^-|_D)=|D|-h_D.
\]
Indeed a vector of \(Z_D\) in the seam annihilator has form
\(u+t e_{20}\) with \(u\in E_6^+\) of model \(G\). Pair \(u\) with
the actual test \(B(1-C)G(c)\). Its read is zero because the axis
vector is weight-null and \(c_{20}=1\). The scalar integral
\(\int_0^1(1-x)G(x)^2\,dx\) is paid at grade at most thirteen,
so \(G=0\). Now \(b^Tu=0\) and \(b_{20}\ne0\) force \(t=0\).

For the full dead mask put \(q=\operatorname{rank}(F_6^-|_Z)\le h\)
by the image of \(BF_6^+\). The space \(F_6^-+CF_6^-\) has
dimension at least six and is contained in \(F_7^-\). Its
projected rank on \(Z\) is at most \(2q\) and the restriction
kernel has dimension at most \(7-z+h\). Thus \(z\le1+3h\).
If all dead clocks are one clock, the projected clock is scalar,
so use \(q\) instead of \(2q\). Hence \(z\le1+2h\le7\).
At \(z=7\), equality also fixes \(h=q=3\) and gives
\(\dim(F_6^-+CF_6^-)=6\).

For any one group \(Z_\lambda\), the space
\((C-\lambda I)F_6^-\) has dimension at least two by the
reflected core cap. It vanishes at \(Z_\lambda\) and lies
in \(F_7^-\), whose restriction kernel has dimension
\(7-z_\lambda+h_\lambda\). Thus \(z_\lambda\le5+h_\lambda\le8\).
At equality eight, \(h_\lambda=3\) and the entire corresponding
seventh kernel is \((C-\lambda I)F_6^-\). Since \(BF_6^+\)
lies in this kernel, it vanishes on the entire clock block,
so the true sixth pure reads at every live occurrence vanish.
In this case the sixth projected rank on those eight sites is
at least four: if at most three, the sixth kernel would fill
the two-dimensional seventh kernel, putting the whole image
\((C-\lambda I)F_6^-\) inside \(F_6^-\), contrary to
noninvariance. Thus the total dead purity dimension \(h\)
is at least four in the group-of-eight case.

### Early positions and two mask consequences

Use the separate clock-eigen leakage lemma in its **sixth-pure
weight-null** form. A nonzero column of \(F_6^+\cap Z_\lambda\)
cannot be supported entirely after eleven: with \(a=0\) its
primitive would then start after eleven, or be zero and give a
common invisible eigenline. Hence this space restricts injectively
through eleven. There are at least \(h_\lambda\ge z_\lambda-5\)
zero-weight sites of this clock by row eleven, and, for an
all-one-clock mask, at least \(\lceil(z-1)/2\rceil\). The literal
origin cannot supply a pivot of any pure.

If all dead axes belong to \(E_7^+\), then \(q=0\) by the
opposite seam, giving \(h\ge z-1\), so \(z\le6\) (or at most
four if they also share one clock). If the origin is dead,
all other dead axes are then individually sixth pure and
have later use by eleven: the pure subspace has codimension
at most one in the dead axis space and zero origin read.

With exactly two dead weights, \(h\ge1\) without that further
assumption. If there is a literal sixth-pure axis its first
later use is by eleven. A mixed sixth line on two distinct
clocks has an independent clock advance, hence both dead
axes belong to \(F_7^+\) and both first later uses occur by
twelve. If instead the mixed line is at one clock and neither
dead column has any later tap before row twelve, then the
later dead index must be at most eleven and the two diagonals
must be unequal: otherwise subtracting the first diagonal
from its clock-eigen pure line would give a primitive drift
vanishing before twelve, forbidden by the leakage lemma or
the invisible-eigenline argument. These are necessary
distribution restrictions, not width-20 exclusions.
