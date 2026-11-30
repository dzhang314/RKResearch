# Only four global tests beyond the attached shared-origin low flag

This is a sufficiency theorem for a specific twenty-row real
DIRK14 architecture, not a constructed method. It names the
four high weighted equations that remain after all ten actual
reverse rows pay the grade-correct low flag. The partial six-row
prefix alone is not enough.

Use the following explicit degree-six fold. Five active old
evaluation sites include reflected clocks 0,1, and are roots
of their monic quintic B; one new physical row shares the old
clock 0. The other nine reflected new clocks are distinct,
disjoint from the roots of B, with monic hull L. The scalar
weights are signed, exact through degree thirteen, and all
ten new physical weights are live. For every old vector v,
its degree-six decoder D is literal on the five old copies.
For old stage profiles through size six the decoder is exact;
the actual old size-seven residuals span B P_1. The old
physical actions at the five copies are the primitive of D
plus delta times its top coefficient f_6. Write I for the
degree-four interpolant of delta at the five copies.

The physical new rows use the reflected-clock version of

    A v = J_c D(v_old) + N Z(v) + k f_6(v_old),
    Z(v)=v_new-D(v_old) evaluated at new clocks,

where c=1-X and N is lower triangular in the forward order.
The true differences are
Z(A v)-N Z(v) in B P_2 + gamma f_6(v_old) with gamma=k-I,
and Z(Xv)-X Z(v) in B P_2. These follow by evaluating the
polynomial remainder of degree at most seven at all five
old copies. Assume k pays the seven true extended marker
moments

    sum_all_active b_i X_i^j delta_i^*=0,   0<=j<=6,

where delta^* uses old delta and new k.

## Actual rows and the four final tests

On each nonzero new clock put G=K Q_1, up to common scale,
where K_i=1/[B(X_i)L'(X_i)] and Q_1 has degree at most one.
Set G=0 at the new origin; let g=G/b_new and choose a real
pole parameter zeta. Put H=(X-zeta)G. Assume gamma annihilates
G P_4. Suppose all ten actual normalized chronological reverse
rows Ahat=diag(b_new)^(-1) N^T diag(b_new) have the true reads

    Ahat 1=X,
    Ahat X=X^2/2,
    Ahat X^2=X^3/3+g(X-zeta),
    Ahat X^j=X^(j+1)/(j+1)+g T_j(X),        j=3,4,5,
    Ahat g=g R_0(X),                       deg R_0<=3,
    Ahat((X-zeta)g)=g R_1(X),              deg R_1<=2,
    Ahat(X(X-zeta)g)=g R_2(X),             deg R_2<=3,
    Ahat(X^2(X-zeta)g)=g R_3(X),           deg R_3<=4,

with deg T_j<=j-1. Relative to the second defect, zeta
need not be a physical clock. The cubic unpadded ratio
is required; a degree-four interpolation at five early
samples is not that condition.

Define D_6=N^T(b_new X^6)-b_new X^7/7. The remaining **four
scalar equations** are

    D_6 perpendicular to B P_1,
    N^T(G X^4) perpendicular to B P_1.

The second holds for the actual weighted action, not a fit
on the low marked columns. With these tests the literal
tableau has true order at least fourteen.

## Exact grade proof

Use candidate primal spaces V_m with duals W_m as follows:

    V_7=B P_1,
    W_8=G P_4,    W_9=G P_3,    W_10=G P_2,
    W_11=span(H), W_12=W_13=0,

and V_m=W_m^perp for m>=8. All vectors are evaluated on
the ten new *physical* labels, including zero. These contain
B P_(m-6) at each grade m>=7. For the nontrivial W_m rows,
multiplying a test by B leaves Q_1 times the indicated
polynomial over L'; its degree is at most seven for
the appropriate polynomial remainder, so its nine-site
leading cardinal coefficient sum vanishes. The new origin
G=0 contributes nothing.

The clock pads satisfy X W_m included in W_(m-1) for
8<=m<=13. In particular X W_8 annihilates B P_1:
the largest cardinal numerator degree is 1+1+4+1=7.
The true normalized marked equations give N^T W_m
included in W_(m-1) for 9<=m<=13. For example W_10 is
spanned by G,H,XH, whose images are in G P_3 by the
specified degrees; W_9 is spanned by G,H,XH,X^2H with
images in G P_4. At W_8 the first four powers already
have images annihilating B P_1; the remaining one is
exactly the last two global tests above. Thus each primal
grade is preserved by one true clock or unary step, with
the gamma defect allowed in V_8.

Actual measured stage profiles are scalar through size
seven because old D is exact through six and the lower
inputs have no f_6 marker; hence the stipulated Z_7 applies.
For higher size m<=13, if all children are of size at most
six then the scalar profile remainder is in B P_(m-6).
If one child u has size >=7, all other children are low:
two large children would give tree size >=15. The
non-scalar part is a scalar factor c^d times the actual
A v_u on the measured rows. The decoder remainder in this
product has degree at most 6+d and vanishes at the five
old copies (which are literal and whose other child
values are scalar). It is in B P_(d+1), a subset of V_m.
The inherited unary remainder lies in V_(|u|+1), so
clock padding places its c^d multiple in V_m. This
establishes actual Z_m included in V_m.

Finally D_j for j=0,1 is zero; D_2=H, and D_3,D_4,D_5
are in W_10,W_9,W_8 respectively. D_6 passes V_7 by
the other two global tests. Thus every true scalar
weighted primitive comparison is exact on the appropriate
rooted input: for 0<=j<=6,

    b^T X^j A v - b^T X^(j+1) v/(j+1)
       = D_j^T Z(v),

with the physical marker term zero by the seven marker
moments. The scalar part cancels by exact degree-thirteen
quadrature and integration by parts. Induct down the
single large subtree of every tree through size fourteen,
allowing a test polynomial of degree at most 14 minus
its size. The other branches are scalar; each unary step
uses a test of degree at most six and replaces it by its
primitive in X. This proves the full real rooted order
claim, with no missing two-large-child products.
