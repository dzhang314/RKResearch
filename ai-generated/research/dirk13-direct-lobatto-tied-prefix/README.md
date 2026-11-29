# A literal non-Hermite real seven-row flag for DIRK13

This is a **positive early component, not a 17-stage order-13 method**.
The seven actual rows have two zero-output dirty slots, three
distinct ghost slots, and a weighted anchor. The third ghost and
the anchor are two separate physical rows at the same clock.
The weighted anchor read has exact rooted order six (and fails the
order-seven bush); this page does not claim a new stage minimum
at order six.

## Why this is a useful low flag

For a prospective 17-stage completion, take eight distinct weighted
clocks including the forward origin, seven distinct ghost clocks,
and two other unweighted dirty rows. A ghost clock may equal a
weighted clock; they are physically separate. Use the weighted
defect tests w c^k up to 12−d and ghost tests g c^k up to 9−d
at forest grade d, together with a zero origin coordinate.
Set the defects of grades 0,1,2 to zero. At grades 3 through 6,
the weighted tests give pointwise zero at every weighted site.

At the seven ghost clocks c_i, choose a nonvanishing quartic
H of degree at most four and h_i=H(c_i). Set g_i h_i equal to
1/product_(j≠i)(c_i−c_j), up to one common nonzero scale, and
put h=0 on the non-ghost rows. The ghost columns of the grades
3,4,5,6 are then respectively 0, span(h), span(h,ch), and
span(h,ch,c²h): multiply each sample h_i by g_i and use the
seven-point Lagrange leading-coefficient functional. The two
dirty axes are unconstrained at these grades.

The only new low products requiring a check are grade 4 times
grade 4 and grade 4 times grade 5. Their remaining g tests are
the leading-coefficient functional at H and XH; both have
degree at most five so vanish. Products with a grade-3 defect
have no g contribution at all. All products through grade 12
have a factor of grade at most six and therefore vanish on the
weighted support. This gives the proposed flag a complete
pointwise-product check whenever its stage locations and action
fits are supplied.

## The early scalar compatibility selects a physical tie

Normalize the anchor clock to 1. Its earlier nonzero taps are
only at 0 and three ghost clocks u,v,w; set its self tap to zero.
Its first six primitive reads require this anchored quadrature
to integrate degree five. Writing Q=(X−u)(X−v)(X−w), these are
the cardinal rule plus the two conditions ∫XQ=∫X²Q=0. They give

    u+v=(12w²−15w+4)/(10w²−12w+3),
    uv=(15w²−20w+6)/(5(10w²−12w+3)).

The two anchor action tests against h and ch fix the h-values
up to scale: if W_i is the anchor tap at ghost i,
W_i h_i=const/Q'(c_i). Let K(t)=∫X Q(X)/(X−t) at a root t;
then W_t Q'(t)=K(t)/t.

At each early ghost row the two dirty taps divided by h_i
are the same constants β1,β2. Write the aggregate normalized
dirty moment as m_k. The first and second early ghosts both
kill the sampled polynomial f=X(X−u)(X−v) in their accessible
ghost taps. The normalized cubic surplus is the same constant
on each. Comparison of their f reads therefore requires
K(u)u²(2v−u)=K(v)v²(2u−v).
After removing the nonzero gap u−v and the common h scale,
the two anchor equations give exactly

    (w−1)²/(10(10w²−12w+3))=0.

The singular pivot cannot satisfy the original anchor equations,
because the cleared u+v numerator is coprime to it. Thus choose
w=1 and u,v=(1∓1/√5)/2. The anchor is the four-point Lobatto rule
with taps 1/12,5/12,5/12,1/12 in order. The last ghost at 1 is
earlier in physical order than the distinct weighted anchor at 1.
No ghost–ghost clock gap has collapsed.

## Literal construction and what is checked

The physical clocks are (0,1/10,1/5,u,v,1,1).
The two dirty rows use just half their clock on their diagonal
and half at the origin. Take the first dirty tap ratio β1=1/100.
The other dirty ratio, the six normalized triangular ghost taps,
and the E4/E5 calibration are given explicitly in replay.py.
Each ghost's origin tap is fixed by the exact row sum. The
anchor's two dirty taps and its own diagonal are zero.

The chosen early h-values are √5−1,−√5−1,10. They are the values
of H0(X)=80X²−90X+20 there. Both Γ_h=Ah and Γ_ch=A(ch) vanish at
the anchor, and (Ah)_i/h_i at the three ghosts is exactly affine:

    403/1200 − (197/2000)√5 − c_i/2.

Every birth of grade 2 is zero, grade 3 is supported on the two
dirty stages, E4/h is constant on the ghosts, and E5/h is affine.
All elementary profiles implied by the low flag agree with
the physical anchor evaluation through forest degree six;
alternatively the independent exact rooted enumeration directly
checks its 37 rooted conditions through order six. All size-seven
tests are nonzero, including the normalized pure bush defect 1/300.

The free global quartic continuation has form

    H(X)=H0(X)+(X−u)(X−v)(X−1)(η0+η1 X)

in normalized anchor time. It leaves this prefix unchanged.
Later ghost and weighted action constraints, the global eight-node
quadrature, and order thirteen are **not yet established**. The
prefix is independent of the disjoint Hermite architectures and
does not use their later live-r parameter.

From this directory, run

    python -B replay.py
    python -B compatibility.py

The literal and independent rooted replay use Python's standard
library and exact rational pairs in Q(√5). The separate symbolic
derivation needs SymPy.
