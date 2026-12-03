# A literal twelve-row old bank with branches 0, 1, 2, 4

This is an independently exact **old-only** inlet for a degree-seven
decoder. It keeps the shared true origin and four branch extrapolation
nodes, but takes dirty branch lengths \(1,2,4\), without the separate
rank-five ninth dirty correction of the original \(0,1,2,3\) bank.
The new old \(F_7\) has rank six rather than five. There is no new
weighted block, completed Runge–Kutta method, or ordinary order claim.

## Actual branch and clean rows

For \(m=0,1,2,4\), set \(a_m=2/(2m+1)\). Use the actual cumulative
trapezoid stages at \(j a_m\), \(1\le j\le m\), with just the
origin shared across branches. Use the Lagrange coefficients
evaluating at zero from the four \(a_m^2\)'s to form the
half-terminal action at clock \(1\). Its actual self tap is zero;
it is the ninth physical row, after all seven dirty stages.
The literal order of the first nine clocks is
\[
       0,\quad 2/3,\quad 2/5,\quad 4/5,\quad
             2/9,\quad 4/9,\quad 2/3,\quad 8/9,\quad 1 .
\]
In particular the two occurrences of \(2/3\) have different
actual \(h=Ac^2-c^3/3\) and genuinely different stages.
The half-terminal extrapolation is the same even-step
argument as in the
[verified ordinary trapezoid construction](../dirk13-twenty-two-half-trapezoid/README.md);
the exact rooted replay here independently checks the pure
endpoint profile through size eight.

Put \(g=6A(ch)-2c^2h\). On a branch \(h=c a_m^2/6\) and
\(g=c a_m^4/6\); the real endpoint and origin give \(h=g=0\).
On the actual first nine rows \(P_5+hP_2+\mathbb Rg\)
has rank nine. In the displayed nullspace normalization
its scalar kernel polynomial is
\[
  \frac{8x(x-1)}{891}(63x^3-77x^2+23x-1).
\]
At each of the three added clocks \(1/8,1/3,9/10\) its
value is nonzero. Each such actual row solves the complete
causal first-nine-plus-self square, integrating \(P_5\)
and annihilating \(hP_2,g\). The taps to previously
appended rows are literally zero in this positive fixture.
The old \(P_7+hP_2+\mathbb Rg\) decoder on all twelve
actual stages is invertible.

## Original rooted profiles and high directions

All 200 original unordered rooted trees through size eight
are evaluated on the actual rows. Rows \(1,9,10,11,12\)
are pure through size seven, and rows \(1,9\) through size
eight (physical indices starting at one). Through sizes
\(1,\ldots,8\) the actual discrepancy ranks are
\(0,0,0,1,2,4,6,10\). The replay verifies that \(F_6\)
is exactly \(hP_2+\mathbb Rg\) and \(F_7\) is exactly
that space plus \(d=c^3h,\ cg\). In particular \(d,cg\)
are actual rooted directions independent modulo \(F_6\).
They are not formal donor coordinates introduced in place
of genuine profiles.

The two inherited pure endpoints have zero actual size-eight
\(\rho_6=Ac^6-c^7/7,\ Ad,\ A(cg)\), verified separately.
The values on the appended clean rows are ordinary high
actions of their literal taps, not constrained by any late
print proportionality. The exact rank-seven group
\(F_6,c^3h,c^4h,c^5h\) on the first nine is also checked.

The only executable predecessor supplies the original
rooted-tree enumeration and exact rank helpers. No
float, order-14 or actual late-row claims occur here.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
