# Every real rank-two six-row cubic old bank has a nonzero supported truthful horizon

This completes the sole unclassified topology in the
[generic old repeated-clock theorem](../erk-cubic-old-rank-two-necessary-repeat/README.md).
Keep a real strict six-row old primitive \(L\) and a true cubic
decoder \(D_R\) for every actual word through length three.
If its actual fourth-word excess \(V\) has rank two, there is
a **nonzero physical old clock \(h\)** such that
\(\ell_h={\rm ev}_hD_R\) is supported only at that clock,
is truthful through length four, and has genuine primitive
\(\ell_h L=I_hD_R\) on the entire old frame.
It is the unique distinct nonzero such horizon, by the earlier
two-horizon chronology. It need not be a single literal row
or the scalar endpoint one. No restriction on the outer scalar
mesh or new ordinary-order bound is asserted.

The earlier theorem leaves only this possible counterexample:
\(d=Lc-c^2/2,\ Cd\) are dependent, the only nonzero repeated
clock is the dirty clock \(a\), and there are exactly two physical
copies of \(a\). A single additional zero may occur but is not
assumed away. We now exclude this topology altogether.

## Original low and fourth reads on the dependent branch

Normalize \(a=1\) by nonzero real scaling. Raw row two is the
first dirty row and has \(d=-1/2,\ f=Ld=0\).
We have \(K=\langle d,f\rangle\), \(D_R Cf\ne0\),
since a clock-invariant \(K\) would give actual rank at least
three. The true \(e=Lc^2-c^3/3\) lies in \(K\).
The actual \(Lf\) and \(G=Lc^3-c^4/4\) are in
\(\langle d,f,Cf\rangle\) because their decoded degree-at-most-three
parts must lie on the single line \(D_R Cf\).
Reading the first dirty row fixes the \(d\) coefficient of \(Lf\)
to zero and that of \(G\) to \(1/2\). Thus every row obeys
\[
 e=\tfrac23 d+\alpha f,\qquad
 Lf=(\gamma+\mu c)f,\qquad G=\tfrac12 d+J(c)f
\]
for scalars \(\alpha,\gamma,\mu\) and affine \(J\).
At a different label the true row has \(d=0\).
Outside the two repeated slots, all nonzero old labels are
distinct by the topology assumed.

If before the second copy of \(a\) there are already the
first three distinct nonzero old labels \(1,b,x\), the
[previous original-gate proof](../erk-cubic-old-rank-two-necessary-repeat/README.md#dependent-dcd-both-the-nonzero-and-zero-fourth-receivers)
checks them without using any subsequent coefficients.
It gives
\[
 f_b=-b^2/4,\quad
 f_x=x^2(2x-3b)/(4b),\quad
 \alpha=4b/3-2,\quad \gamma=-\mu b,\quad
 \mu=-b/(2x-3b).
\]
Neither \(b\) nor \(x\) can be zero in those positions:
that would have \(d=f=0\) and duplicate the origin.
The nonzero \(Lf_x=-x^2(x-b)/4\) guards \(2x-3b\ne0\).

There are only four possible positions of the second copy of
one. All raw indices in what follows are one-based.

## Second copy at raw three

Let the actual raw-three tap into the first nonzero row be \(j\).
It is nonzero, or the two rows would coincide. At this copy
\(d=j-1/2,\ f=-j/2\); its actual reads fix
\(\alpha=-2/3,\ \gamma=-\mu,\ J(1)=-1\).
Raw four at a different clock \(b\) has from its two clock-one
donors the actual
\[
 f_b=b^2(2b-3)/4,\quad Lf_b=-b^2(b-1)/4,
 \quad G_b=b^2/2-b^4/4 .
\]
Here a zero raw-four clock would have net donor sum zero, then
\(Lc^2=0,\ e=0,\ f=0\), duplicating the origin.
Thus \(b\ne0,1\). The nonzero \(Lf_b\) removes \(2b-3=0\).
The original ratios are
\(\mu=-1/(2b-3)\) and
\(J(Y)=-1-\frac{b-1}{2b-3}(Y-1)\).

Let \(x\) be the next actual old clock and \(w\) its tap into \(b\).
Eliminate the total of its two old clock-one taps using
\(Lc=x^2/2\). Their split is then read by the actual \(f_x\)
because their two \(d\) values differ by \(j\).
The remaining original \(Lc^2,Lf,Lc^3\) equations form
the checked linear system on \((f_x,w)\).
Its augmented determinant is
\[
             -\frac{b\,x^2(x-b)^2(b-1)(x-1)}{4(2b-3)} .
\]
Every new nonzero \(x\) is excluded. At \(x=0\) the system
is homogeneous; its two tested two-by-two minors are
\[
 \frac{b^2(b-1)(2b-1)}{3(2b-3)},\qquad
 \frac{b^2(b-1)(4b-5)}{3(2b-3)}.
\]
They cannot both vanish. Thus \(f_x=w=0\), the two old
clock-one taps are zero too, and the clock-zero row
duplicates origin. This leaves no raw-five stage in the topology.

## Second copy at raw four

Raw three at the distinct nonzero \(b\) has
\(f_b=-b^2/4,\ \alpha=4b/3-2\).
At the second dirty row write \(F\) for its true \(f\).
It is nonzero: otherwise its first old tap is zero, and
\(Lf=0\) kills its \(b\)-tap, duplicating its first copy.
The actual first dirty tap is \(-2F\).
The original \(Lc,Lc^2\) equations then guard \(3b-2\ne0\)
(otherwise \(F=0\)) and give the \(b\)-tap and actual defect
\[
 \frac{4(b-1)F}{b(3b-2)},\qquad
 d=-\frac12-\frac{2bF}{3b-2}.
\]
In particular the two dirty defects are distinct.
The actual higher reads give
\(\gamma=-\mu b,\ \mu=b/(3b-2)\) and
\(J(1)=-1+4(b^2-1/2)(b-1)/(3b-2)\),
independently of the unknown \(F\).
The other affine value is \(J(b)=b^2-2\).

At the next raw-five clock \(x\) again eliminate the total of
the two clock-one taps by \(Lc=x^2/2\), and read their split
with the actual \(f_x\).
The remaining \(Lc^2,Lc^3,Lf\) system on \(f_x\) and the
\(b\)-tap has augmented determinant
\[
             -\frac{b^2x^2(x-b)(b-1)(x-1)^2}{4(3b-2)} .
\]
A new nonzero \(x\) is impossible.
If \(x=0\), the original homogeneous \(2\times2\) minors
\[
 \frac{b^2(b-1)(5b-4)}{3(3b-2)},\qquad
 \frac{b(b-2)(b-1)}{3(3b-2)}
\]
cannot vanish simultaneously. Thus \(x=0\) also duplicates origin.

## Second copy at raw five or six

When it is at raw five, its literal predecessors are
\(0,1,b,x\) with the checked earlier nonzero distinct
\(b,x\) and their \(f,\alpha,\mu,J\) above.
The row's actual first dirty tap is \(-2f\);
the other two are at \(b,x\).
Use its actual \(Lc\) to express
\(d=-2f+b\,w_b+x\,w_x-1/2\).
At target \(c=1\), subtracting the real
\(e=(2/3)d+\alpha f\), \(Lf=\mu(1-b)f\) and
\(G=d/2+J(1)f\) makes the three equations homogeneous
on \(f,w_b,w_x\).
Their determinant is the exact unit
\[
             \frac{b^2x(x-b)(b-1)(x-1)^2}{2(2x-3b)} .
\]
All factors are guarded by earlier true rows and distinct labels.
The only solution is the original dirty state and also its
literal same row, contradiction.

If the second copy is delayed until raw six, raw five
has already been excluded by the previous distinct-prefix
determinant: a new nonzero receiver fails that exact gate,
and the apparent zero branch is excluded by its two original
homogeneous minors. This uses only the actual previous taps,
so the later copy cannot repair it.

These cases exhaust the only topology without a supported
nonzero truthful fourth horizon. The weaker statement in
the earlier packet remains valid, and this completes it
without changing that packet or assuming a literal old
endpoint at a specified scalar clock.

## Replay

Run `SYMPY_GROUND_TYPES=flint python3 -B verify.py`
and `sha256sum -c MANIFEST.sha256`.
All displayed matrices are of original causal scalar-word
equations; the replay checks each exact determinant and
the relevant alternative zero minors.
