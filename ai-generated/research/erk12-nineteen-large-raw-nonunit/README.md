# Nine active raw clocks: the off-unit repeated living pair is impossible

**Result.** In the real strict width-nineteen ordinary ERK12
[large raw chamber](../erk12-nineteen-large-raw-ingress/README.md)
with nine distinct \(h\)-active raw clocks, the unique
repeated living label cannot be different from one.
The unit case is separate. In particular no claim about
general width nineteen or a lower pure-rank pair is made.

Use the actual notation and grades of the preceding
packet. There are eleven raw rows, two literal silent
axes \(U=\langle e_2,e_3\rangle\) already in \(F_3\), and
nine active raw rows at distinct clocks. The anchored
\(hP_3\)-kernel is \(F_6\cap G=U+wP_4\), with \(h_iw_i\)
equal to the nine-clock barycentric vector on the active
raws. Crucially \(F_4=U+wpP_1,\ F_5=U+wpP_2\) for a
nonzero \(p\) of degree at most one. This is a true
paid rank statement, not a numerical head fit on
only the live rows.

If the repeated living pair is off unit, the comparison
in the ingress has zero coefficient of the true late
spill \(\eta\): its two genuinely unequal amplitudes
cannot both match the same scalar value at a nonzero
score. Thus the true \(XD(c)=T+u+wQ(c)\) holds **on every
original row**, where \(u\in U,\ T=e_{19}/(42b_{19})\)
and \(\deg Q\le4\). In particular
\(XD(c_i)=w_iQ(c_i)\) on every active raw, with no
unpaid raw unit exception.

## 1. A paid square gives a genuine rational fit

Set \(f=wp\).
Both \(f,Cf\) are genuine grade-four pures. Consequently
\(C^k f^2\) for \(0\le k\le2\) are genuine grade-eight
pures, distributing their clock factors over these two
paid factors. The actual \(h,hC\) tests give \(hf^2P_3=0\)
(the highest grade is \(2+8+1=11\)).
This row is supported only on the nine active raw
coordinates. The kernel of these four scalar moments
is the nine-node barycentric vector times \(P_4\),
since those evaluations are of rank five and kill the
four moments. At the nine distinct labels it gives
\[
                         w_i p(c_i)^2=P(c_i),\qquad \deg P\le4 .
\]
The polynomial \(P\) is nonzero, since \(w_i\ne0\) on
all nine and \(p\) cannot vanish there identically.
Combining the two actual numerical relations on all
nine raw labels proves the polynomial identity
\[
                           P Q=XD\,p^2 .
\]
Both sides have degree at most eight; no division at
an occupied zero of \(p\) occurs.

## 2. Genuine primitive tests including an occupied pole

Take the first nonzero living clock \(x\) in physical
order. It is a root of \(D\) and precedes both peers of
the late repeat: the actual measured prefix contains two
different living clocks and original terminal is late.
The only non-interior candidates there are zero and
clock one, and clock one is only at the final terminal
in the current off-unit repeat case. At \(x\) all
\(F_6\) values vanish: its sole living spill is
supported on the later pair. Every true tested input
below is zero at every strict predecessor of \(x\):
it is cleared at all raw rows, and has an \(X\)
factor on the earlier living clock zero. Thus its
strict numerical advance is zero and its actual
scalar primitive must be zero at \(x\).

If \(p\) is constant, or if \(p\) is affine and
does not divide \(P\), then \(P\) is a scalar
multiple of a factor of \(XD\). The same is true
if \(p\) has root \(a\) at an occupied active raw
clock and divides \(P\) exactly once: otherwise
\(XD(a)\ne0\) and \(w(a)\ne0\) give \(Q(a)\ne0\),
contrary to the required double zero of \(P Q\).
In that exceptional occupied case all other roots
of \(P\) are simple fixed roots as well.
For any of these alternatives use the genuinely
grade-five input \(X(P(c)-wp^2)\), with the
two literal raw mask values cleared by \(U\).
Here \(wp^2\) is already grade four, since \(p\)
is at most affine and \(wp,Cwp\) are genuinely
grade four. It agrees with \(P(c)\) on every
active raw, including the occupied root.
This gives \(J[XP](x)=0\). The fixed split-181
gate works even if \(P(x)=0\), forbidding this.

In the remaining affine case put \(V=P/p\).
It agrees with the true \(wp\) at every active raw:
away from the root this is ordinary division,
and at any occupied raw root the case in which
\(P\) is divisible exactly once was already handled,
so both sides are zero. The degree of \(V\) is at
most three and \(V\) divides \(XD p\). Either it
is a scalar multiple of a factor of \(XD\), or it
is a scalar multiple of \((X-a)V_0\) for a factor
\(V_0\mid XD\) of degree at most two (possibly
already including \(a\)). Take the two inputs
\[
                    X(V(c)-wp),\qquad X^2(V(c)-wp),
\]
clearing both raw masks. Both are true grade five
by \(F_5=U+wpP_2\) and the scalar degree bound.
They give \(J[XV](x)=J[X^2V](x)=0\).
The first suffices if \(V\) is fixed; otherwise
put \(M_j=J[X^j V_0](x)\). The two equations
\(M_2-aM_1=M_3-aM_2=0\) imply
\(M_1M_3-M_2^2=0\) without dividing by any
individual moment. The split-43 gate forbids
this for every relevant fixed \(V_0,x\),
regardless of where the affine root \(a\) lies.

## 3. Complete exact verification

Run `python3 replay.py` (standard library only).
The first gate checks all 285 factor/endpoint
choices at a full split of \(D\) modulo 181,
including endpoints belonging to the factor, with
product 141. The second checks all 110 two-moment
determinants modulo 43, with product 20. Both prime
splits retain the leading coefficient, all simple
fixed roots and the excluded endpoints 0 and 1;
all integration denominators are units. The
complete products are symmetric in the algebraic
roots of \(D\), with only these rational
denominators, so their nonzero reductions certify
the characteristic-zero statements for every root
ordering. The accompanying stock Lean module
checks the same inventories. The actual paid
tableau transfer is the written proof above.
