# A late rough row forces an earlier first-honest tap

**Result.** In the fixed literal quiet complementary
rank-seventeen chart of the
[packed-donors packet](../erk12-nineteen-quiet-complementary-packed-donors/README.md),
if there is a rough row after the third positive honest,
then the first positive honest has a genuine nonzero tap
into some rough row before the third. The index tuple
\((i_p,i_a,i_{b_*})=(10,11,13)\) is excluded even if
any of the later rough first-tap reads vanish.
Consequently third positive honest at physical13 forces
the exact prefix \((10,12,13)\), with the literal
\(A_{11,10}\ne0\). This is a necessary chronology,
not a closure of the remaining quiet chart.

Use the same normalized strict tableau and all actual
symbols from that packet. \(P\) is the true grade-six
honest \(p\)-indicator; \(AP\in E_7\) has exact honest
read \(U_1(z)\), nonzero at \(a,b_*,c_*,d_*\).
For a rough row after \(i_p\) its numerical \(AP\)
read is precisely its actual tap from \(i_p\): any
additional honest \(p\)-peer is at 18, strictly too
late. All such rough \(s_i\ne0\) and their labels
are distinct, including from the four \(G_p\) roots.
Use the actual comparison polynomials \(P_{p,a}\),
\(P_{p,b_*}\) of degree at most three and their
paid leader law (1) from the packed-donors proof.
The exact fixed \(C_a,C_b\) defined there are cubic
and coprime.

## 1. It suffices to count genuinely nonzero rough AP reads

Suppose all actual nonzero rough \(AP\) reads
were after \(i_{b_*}\). If there are none, the
previous AP-honest proof already excludes every
rough position after third. Otherwise let \(B\)
be the hull of only the rough labels where
\(AP\ne0\). Its degree \(k\ge1\) now need not count
every physically later rough coordinate.
The true \(s\odot AP\) Cauchy transform has
denominator \(G_p B\) and numerator \(N\) of
degree at most \(k\) from its three genuine
\(sP_2\) moments. As all roots of \(B\) are
physically after third, \(B\) divides both
actual comparison polynomials.
Precisely the same four later honest values
and the genuine cubic leader law give
\[
               -N(P_{p,a}/B)=C_a,\qquad
               -N(P_{p,b_*}/B)=C_b .
\]
The nonzero cubic leader forces \(\deg N=k\).
This contradicts their exact coprimality.
Thus any rough *position* after third forces
a nonzero first-honest rough tap somewhere
strictly between \(i_p\) and \(i_{b_*}\).
No assertion was made that every rough row
after third was itself in the Cauchy support.

## 2. Exact earliest tuple with one intermediate rough

Suppose \(i_p=10,i_a=11,i_{b_*}=13\)
while the fourth and fifth honest are 16 and 17.
The three actual rough positions after \(p\)
are precisely 12,14,15. Write \(\rho=c_{12}\);
let \(B_{\rm late}\) be the monic hull of the
actual 14,15 rough clocks and \(B=(X-\rho)B_{\rm late}\).
Here include all three in the Cauchy denominator,
regardless of any zero numerical \(AP\) reads there.
The same true moment transform is \(N/(G_pB)\),
\(\deg N\le3\). Strictness at actual second
honest11 gives \(B\mid P_{p,a}\). The four actual
honest values then give
\(-N(P_{p,a}/B)=C_a\); hence \(P_{p,a}/B\) is
a nonzero constant and \(N\) is proportional
to the entire fixed cubic \(C_a\).
This is independent of which actual later raw
receives a nonzero \(AP\) read.

Strictness at third honest13 gives
\(B_{\rm late}\mid P_{p,b_*}\).
The polynomial
\[
                            -N(P_{p,b_*}/B_{\rm late})
\]
has degree at most four. On the three realized
later honest values \(b_*,c_*,d_*\) it reads
\((z-\rho) C_{p,b_*}(z)\), by the honest residue
formula: cancel only those distinct late clock
factors in \(B_{\rm late}(z)\), all nonzero.
Its quartic coefficient is
\((b_*-p)[X^3]C_a/(a-p)\) by the actual cubic
leader law, which is exactly the leading
coefficient of \((X-\rho)C_b\).
Thus for a real \(\lambda\)
\[
     -N(P_{p,b_*}/B_{\rm late})
        =(X-\rho)C_b+\lambda H,\qquad
     H=(X-b_*)(X-c_*)(X-d_*).
\]
The difference of the two indicated degree-four
polynomials has degree at most three and vanishes
at the three true honest labels, giving this
exact identity. Reducing modulo \(C_a\) now says
\[
        \operatorname{rem}_{C_a}(X C_b)
        -\rho\,\operatorname{rem}_{C_a}(C_b)
        +\lambda\,\operatorname{rem}_{C_a}(H)=0 .
\]
These three remainders are independent at every
fixed orientation, by the exact \(3\times3\)
determinant below. This excludes the tuple,
with no restriction on the numerical value
of the actual intermediate rough clock \(\rho\)
other than the already earned distinctness.

If \(i_{b_*}=13\), the prior first/second cutoffs
allow just \((10,11,13),(10,12,13),(11,12,13)\).
The first has just been excluded, the last was
packed-consecutive. Thus \(i_p=10,i_a=12\).
There are further rough positions after third
(14,15), and physical11 is the sole rough position
between first and third. §1 therefore forces
the actual \(A_{11,10}\ne0\).

## 3. Exact determinant replay

[replay.py](replay.py) uses the fixed rational
cardinals and divided differences of the
[packed-donors replay](../erk12-nineteen-quiet-complementary-packed-donors/replay.py).
For each of the 60 ordered distinct \(p,a,b_*\),
form \(C_a,C_b\) exactly as there, and take the
coefficient columns in order
\(\operatorname{rem}(X C_b),\operatorname{rem}(C_b),
\operatorname{rem}(H)\), with coefficients
in ascending degree \(0,1,2\).
Modulo 181 all 60 determinants are nonzero,
with product **15**.
The leading coefficients of \(C_a\) are units
at this split by the previous replay and checked
again before division. Hence reduction preserves the
exact polynomial remainders. All five fixed \(D/132\)
roots reduce distinctly at any place above 181;
the varying \(\rho\) and its possible real coefficient
\(\lambda\) are not reduced at all.
This proves independence over the original reals.

The source is an exact original-tableau deduction
with a finite rational replay, not a complete
width-nineteen or native lower-bound proof.
