# Ten old rows with a degree-six decoder and five true evaluation copies

This is a real causal old bank for a different twenty-stage DIRK
search. It supplies ten old rows, five literal scalar evaluation
copies, and an exactly two-dimensional size-seven decoder residual.
It does not supply a complete DIRK method or improve any stage bound.

Start from the embedded rational eight-row bank. Write h for its
actual cubic defect A c^2-c^3/3. The old feature vectors are the
seven scalar powers 1,c,...,c^6 and the three nuisance columns
h,ch,c^2h. On the initial eight rows their evaluation matrix has
rank eight. The decoder will invert the square ten-row feature
matrix, using new rows with zero nuisance entries.

## A real ninth-copy pivot

Let p,q be the scalar parts of the two feature kernel vectors on
the eight old rows, as obtained by exact rational elimination.
At the proposed ninth copy x, the remaining relation among
nine columns is the combination with scalar value zero at x.
Its primitive value must also vanish at x for the new row to
integrate all seven scalar features and kill the three nuisances.
The replay computes the compatibility exactly:

    p(x) Jq(x)-q(x) Jp(x)
      =-x^4(x-2)(x-1) S(x)/34292160,

where J is integration from zero and

    S(x)=2112 x^6-19008 x^5+61860 x^4-88641 x^3
         +53130 x^2-5376 x-4088.

Use the unique negative root x in (-21/104,-1/5) and make the
tenth clock 3. The sextic is irreducible; its selected real root
and interval are checked by exact root counts. The two added
feature rows have zero nuisance values. Over the exact real
number field Q(x), invert the resulting square feature matrix
and let D be its first seven inverse rows. The new physical
rows are evaluation of JD at x and 3. The ninth has exactly
zero at the later tenth coordinate. All ten physical rows
are lower triangular with the stated row sums and actual cubic
defect h extended by zeros.

## Five evaluations, only three integrations

At any physical old row with h=0 the feature inverse means
evaluation of D at that clock equals its literal coordinate,
for every old vector, not merely on formal tree inputs. The
five such evaluation copies checked here are

    0, 1, 2, x, 3,

where the original bank has a second dirty clock at 1. Let
B5 be the monic hull of these five evaluated sites. The
literal integration copies are 0,x,3. At old 1 and 2 the
physical row differs from evaluation of JD by respectively

    (1/2688) [X^6] D,       (653/924) [X^6] D.

These are complete column identities, not estimates of a
single stage use. They hold because the old rows integrate
the lower six scalar powers and kill the nuisance features.

The replay generates all 85 actual rooted elementary stage
vectors through size seven. All five selected coordinates
are the ordinary scalar values throughout. The true old
stage deviation spaces F6,F7 have dimensions three and five;
D kills every size-at-most-six deviation. Their degree-six
decoder residual at size seven has dimension exactly two
and vanishes at all five evaluation copies, hence is exactly
B5 P1. This shrinkage from a three-copy principal band is the
new rank slack; no completeness property of a late flag is
asserted.

## What a late completion would have to restore

An ordinary late block with scalar clocks c_i can read old
data v using the causal formula

    (A v)_late = (J D v_old)(c_i) + N Z(v) + k_i [X^6]D v_old,
    Z(v)_i = v_i - (D v_old)(c_i).

If both extra old evaluation copies 1,2 are weighted, k is
not optional. Apply the true weighted scalar tests to the
bush input v=c^6: its residual Z is zero, and the two old
coordinate defects above are nonzero. Let X_i=1-c_i. With
b exact through degree thirteen, the first seven true
weighted unary conditions are exactly

    sum_late b_i X_i^j k_i =
      -sum_oldcopies b_i X_i^j delta_i,    j=0,...,6,

where delta is the displayed two-coordinate defect and zero
at the other three copies. With k=0 the first two conditions
force both mismatched old weights zero. With ten distinct live
late sites the displayed system has rank seven and three free
coordinates; seven chosen columns are a signed Vandermonde
pivot, so this restoration is possible on arbitrary such
scalar geometry. It pays these true unary tests only.

There is also a sharp old width constraint. A degree-six
decoder exact through size seven would require seven
independent scalar directions modulo all F7 deviations.
In the real causal architecture with a live nonzero true
copy and at least two distinct nonzero clocks, F5 has
dimension at least two and each of F5->F6->F7 grows strictly.
Indeed a stationary step gives a common deviation space
invariant under multiplication by the clock and A. Its
causal clock-fiber quotient would satisfy both quadratic
and cubic stage moments at the first nonzero surviving
copy clock, forcing its self coefficient to be that clock
divided by both two and three. Thus F7 has dimension at
least four, requiring at least eleven old rows for the
stronger degree-six task. The present ten-row decoder
deliberately leaves the thin two-mode residual at size seven.

Replay with Python and SymPy 1.14:

    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS
