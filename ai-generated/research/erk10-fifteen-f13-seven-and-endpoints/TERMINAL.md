# Division-free late-terminal obstruction over \(\mathbb F_{13}\)

The raw short-word proofs for the
[eight-label one-triple](../erk10-five-opening-eight-label-triple/README.md),
[eight-label two-pair](../erk10-five-opening-eight-label-pairs-zero/README.md),
[nine-label one-pair](../erk10-five-opening-nine-label-one-pair/README.md),
[seven-label late-endpoint](../erk10-five-opening-seven-label-endpoint-repeat/README.md),
and [eight-label late-endpoint](../erk10-five-opening-eight-label-endpoint-repeat/README.md)
charts reduce to four exact scalar moments, before taking
the rational Cramer inverse. The earlier physical/grade
assumptions remain in force.

With the horizon normalized to 1, set
\[
 M=Y^2(Y-q)^2,\quad U=(Y-1)(Y^2+mY+n),\quad \nu=(Y-t)U.
\]
The necessary conditions are
\(I(UJM)=I(YUJM)=I(\nu M)=I(Y\nu M)=0\) and \(q\ne0,1\).
If the original normalized horizon is \(H\), changing
variable by \(Y/H\) gives these same equations with
nonzero scalar factors. The two quadratic roots, \(t\)
and the horizon must all be distinct; the roots may
include a late endpoint at zero.

The first two affine equations retain all \(m,n\), including
singular Cramer solutions. Put \(s_i=I(UY^iM)\); test the
remaining equations \(s_1=t s_0,\ s_2=t s_1\) without
division, including \(s_0=0\). There are exactly two points:
\[
         (q,m,n,t)=(4,2,10,10),\qquad(4,6,9,1).
\]
In the first \(Y^2+2Y+10=(Y-1)(Y-10)\) collides with both
the horizon and \(t\); in the second \(Y^2+6Y+9=(Y-10)^2\)
and \(t=1\). Neither is a valid distinct tail. Both are
in the characteristic-13 singular Cramer cell.
This is a prime-field proof, not an assertion over all
characteristic-13 extensions.

The earlier paid-field structural results and this receipt
therefore close the eight-/nine-label unique endpoint, and
the seven-/eight-label exactly-two endpoint charts, over
\(\mathbb F_{13}\). This adds no live-mass assumptions
to those raw physical proofs. The nine-label exactly-two
endpoint and ten distinct results already were paid-field
proofs. No unrestricted ERK stage bound follows.

    python3 -B terminal_scalar.py
    python3 -B late_endpoint.py
    lean --threads=1 ERK10F13PaidLateTerminal.lean

The scalar residue chunks and root profiles are verified on
Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1.
The actual physical implication is the cited mathematical
work, not a native tableau theorem.
