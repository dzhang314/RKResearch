# A genuinely independent three-pre-anchor-ghost family

This is a real six-row **low flag** for the signed live-grade-six
architecture, not seven completed ghost rows or an order-13 method.
In contrast to the earlier Radau prefix, all three independent
ghosts precede the weighted anchor, their first two clocks have
opposite signs, and the weighted anchor has a strictly nonzero
diagonal tap. The ratio of those first two clocks ranges over a
proved interval; this is not a disguised physical rescaling.

Use normalized chronology 0,d,u,v,w,1 with a true zero first row
and d=−1/4 a single dirty input. For a free ratio r put

    v=r u,       w=−r(r+1)u/(r²−4r+1).

Set the ghost amplitudes h_1,h_2,h_3 as reciprocals of

    k_1 = 1,
    k_2 = −(2r−1)/(r³(r−2)),
    k_3 = (r²−4r+1)^4/
          [r³(r−2)(r+1)²(5r²−14r+5)].

The dirty tap at ghost i is h_i β with β=u³/[6d(u−d)].
For the first/second/third ghost solve m=1/m=1,2/m=1,2,3 moments
for its 1/2/3 normalized ghost taps. In each case the right
side is \(k_i x_i^{m+1}/(m+1)-β d^m\), plus the already known
grade-four constant at m=3. Set the origin tap by the row sum.
The exact symbolic replay verifies that the second and third
primitive conditions have their required values: all rows have
C(2), E3 lies on the dirty axis, E4/h is constant on the ghosts,
and E5/h and Ah/h are affine on the ghosts. As only three
ghost sites have appeared, E6/h and A(ch)/h have automatic
quadratic interpolants.

For the weighted anchor use the degree-four cardinal weights on
0,u,v,w,1, and zero dirty tap. These make C(5) automatic. The
remaining early linear read Ah=0 has exact residual −P/D, where D
is a checked nonzero denominator and, grouping P by powers of u,

    P = (20r⁴+20r³)u⁴
      + (−20r⁴−40r³−20r²)u³
      + (10r⁴+18r³+18r²+10r)u²
      + (−16r³+16r²−16r)u
      + r³+1.

For every r in [−0.500001,−0.499999] there is exactly one root u
in (1.7637,1.7640). The exact rational enclosure checks opposite
endpoint signs and a strict derivative sign through the entire
rectangle; continuity gives the root for each r. There all
clock gaps, amplitude inverses and D are nonzero. At r=−1/2,
v=−u/2, w=u/13, h=(1,5/32,265/28561), and the equation reduces to

    10u^4+10u³+17u²−112u−7=0.

The anchor self tap is in (0.33,0.36), the grade-six primitive
error is in (−0.12,−0.08), and A(ch) is in (−0.04,−0.02).
All three intervals hold through the rectangle. The latter
two terms select separate nonzero coefficients of the live
coordinate U on this first weighted row. With the original
scalar root a in (0.42,0.43), scale every clock and A entry by a.
The guarded signed-isotropy calculation gives U(a)≠0. The code
checks physical scale separation from every other weighted site.

The construction supplies a new exact real geometry parameter
and a genuine anchor self tap, not a certificate of the higher
Jacobi divisibility, the remaining four ghosts, or the seven
weighted completion rows. A moving scalar anchor still uses
the same normalized formulas with physical scaling by a.

Run `python3 -B preanchor.py` with SymPy after the interval
arithmetic companion extension.py. The code constructs the rows
as exact rational functions of the isolated u(r); intervals
are only used to prove real existence and strict guards.
