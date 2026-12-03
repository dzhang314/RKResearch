# A dirty thirteenth old row with five measured copies and a four-column degree-eight seed

These are two exact, causal thirteen-row **old blocks**.
There are five individually through-seven-pure measured
copies. The new thirteenth old row is pure through six
and has a **strict original size-seven deviation**. The
detector still has degree eight with kernel \(F_6\);
its genuine grade-nine residual seed is now \(BP_3\)
for the five-site measured hull rather than \(BP_2\).
No new-side matrix, scalar attachment, ordinary method,
or improved bound is asserted.

## Change to the literal old row

Use the two exact twelve-row prefixes of the
[thirteen-old pure-append packet](../dirk14-thirteen-old-degree-eight-pure-inlet/README.md).
The two old real embeddings and their established old
taps remain unchanged on the first twelve rows.
Keep the same unscaled thirteenth clock \(t=1/2\),
and the same eight actual selectors
\(E_1,E_8,\beta,\nu,E_{10},E_{11},E_{12},E_{13}\)
in one-based physical order. On the eight scalar
inputs \(1,T,\ldots,T^7\), set the row targets
\[
           (A_o T^j)_{13}
                =t^{j+1}/(j+1)+\mathbf1_{j=5}/4096 .
\]
This is an actual solve on the pinned eight-column
scalar matrix, not a change to a computed tree value.
The same physical scale \(c=\lambda T\) is applied
to every old row. The new unscaled self is strictly
between \(1.434\) and \(1.435\) in both embeddings,
and every donor comes from the original earlier
rows or this actual self.

The selectors annihilate the actual earlier \(F_6\)
extended by a zero coordinate. The last selector is
the new literal self; earlier purity is not needed
to form that scalar column. To show the actual new
coordinate of \(F_6\) is zero, induct on tree size
through six. A child through size five has its true
deviation annihilated: its earlier part is in the
old \(F_5\subset F_6\), and its own thirteenth
coordinate is already zero. The remaining scalar
primitive is degree at most four and exact.
Products of these true child values are pure.
The first chosen displaced scalar primitive is
\(\rho_5=A_o c^5-c^6/6\), an actual size-seven
deviation with value \(\lambda^6/4096>10^{-5}\)
at the appended row. It vanishes at the five
measured copies (old positions \(1,8,10,11,12\)).
All original rooted profiles through size eight
are independently evaluated, with 200 profiles
per embedding, including equality at every earlier
row and the distinct purity grades.

## Same decoder, enlarged original grade-nine hull seed

Since the physical clock vector and the extended
\(F_6\) are unchanged, the nine scalar columns and
the four \(F_6\) columns still give the **same**
actual decoder \(D\) of degree eight. The old
\(F_7\) prefix was rank five. The original
\(d=c^3(A_o c^2-c^3/3)\) still has zero thirteenth
coordinate (purity through six suffices), so the
original five-dimensional extended \(F_6+\langle
d\rangle\) is independent of \(\rho_5\) and its
nonzero thirteenth coordinate. The full \(F_7\)
has rank exactly six: restricting to the first
twelve old rows has rank five and adds at most
one thirteenth coordinate. The replay also checks
all actual size-seven defect inputs in this span.

Let \(B\) be the hull of the **five** measured old
clocks. These five evaluations agree with their
literal old coordinate on the whole decoder, because
they kill \(F_6\). The same is true of the sixth
evaluation coordinate \(c_{13}\) (pure through six),
but it is **unmeasured**: the intended old output
support excludes it, and it is not a through-seven
copy. The three decoded inputs \(D(d),D(cd),D(c^2d)\)
are exactly as in the old pure-append bank and vanish
at this sixth coordinate as well. In contrast,
\(D(\rho_5)(c_{13})=\rho_5(c_{13})\ne0\).
All four polynomials vanish at the five measured
sites, and their actual leading degree-five through
eight coefficient matrix is live. Thus they span
\(BP_3\) exactly.

In a prospective literal folded extension built
with this decoder and the usual primitive formula,
the new rows are individually pure through size
seven by the actual \(F_6\) kernel and scalar degrees
through five. Hence the genuinely rooted input
\(\rho_5\), the original \(d\), and its two actual
leaf pads \(cd,c^2d\) have zero new values, and
their residuals would give \(BP_3\subseteq Z_9\).
This is the changed measured-hull inlet; it is
not a claim of any new physical reverse row.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
