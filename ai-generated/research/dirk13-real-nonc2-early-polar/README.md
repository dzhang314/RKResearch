# No vertical signed reverse entrance before two distinct proper scalar clocks

This elementary chronological fact uses just the three physical reads

    Nv=vY,    N(vY)=v Y²/2,    N(vY²)=v Y³/3+d,

where multiplication by Y means coordinatewise multiplication by the
actual numerical clock. Equivalently N(vp)=vJp+dTp for deg p≤2
with **T1=TY=0, T(Y²)=1**. N is lower triangular in the displayed
chronology. No higher adjoint, distinctness or nonvanishing of output
weights, scalar moment exactness, or assumption about the *number*
of d-labelled clocks is needed. The saturated non-C(2) reverse
staircase supplies these three reads.

Suppose all earlier physical rows with v≠0 have clock among 0,h,
with at most one nonzero h, and c_i is the clock of a candidate
(v_i,d_i)=(0,d_i≠0). Use p(Y)=Y(Y−h), or p=Y² when no nonzero
clock has yet occurred. Every preceding v_jp(Y_j) and the current
one vanishes, so its causal primitive is zero. But v_i=0 and Tp=1
make the required right side d_i≠0. This excludes a head-only
entrance at ANY clock, new or repeated, in this situation.

If instead a new independent direction first occurs at a previously
seen regular label y with v_i≠0 and d_i/v_i differing from an earlier
nonzero-v representative e, apply the same-clock lower-triangular
unit shear S subtracting (v_i/v_e) times row e from row i.
Replace v,d by Sv,Sd and N by S N S⁻¹. S commutes with diag(Y),
so **exactly these same three physical reads are preserved**, as is
triangularity. The current pair becomes (0,d_i−v_i d_e/v_e≠0);
earlier scalar labels are unchanged. This reduction does not divide
by an aggregate weight or identify the two physical observations.

With the additional full nine-read flag and the already proved
[generic](../dirk13-real-nonc2-third-polar-entrance/README.md),
[coincident](../dirk13-real-nonc2-third-polar-coincidences/README.md),
and [quadratic-exception](../dirk13-real-nonc2-third-polar-golden/README.md)
theorems, even a first split after exactly two regular proper scalar
labels is excluded. The elementary degree-two argument by itself
makes no claim about that later case.
