# A real truthful old contact with the actual fifth Jacobi primitive in its lower span

This is a strictly explicit **twelve-row old bank**, not a full
RK method or an upper-bound claim. Its literal decoder has degree
five, the independent old primitive responses have grades six and
seven, and the old half-clock row is truthful on arbitrary input.
In addition the actual lower primitive plane contains the precise
Jacobi difference \(X(U_5-J_5)\) needed for a grade-seven rank
collapse in the [relaxed six-degree contact chart](../erk12-f12-truthful-contact-relaxed-nineteen-ten/).
No raw rows or order claim are attached to this old bank.

Use the pinned F9 starting frame and chronological old construction
as in the independent contact control, now with
\(\theta=5/2,\ \sigma=1/2,\ \rho=2/5,\ h=1/2\) and normalized
\(H=h/\rho=5/4\). Let \(J_5\) be the monic quintic orthogonal
for \(X(1-X)\); \(J_5(h)=0\) exactly. On the actual normalized
two-dimensional derivative source (degree at most five, roots
\(0,1,\sigma\), and the original \(\Lambda_\theta\) contact),
solve the two true primitive values
\[
 JP_*(1)=-J_5(\rho),\qquad
 JP_*(\sigma)=-\sigma J_5(\rho\sigma).
\]
The third literal target \(JP_*(x)+xJ_5(\rho x)=0\) gives the
nontrivial cubic
\[
 432246x^3-889317x^2+533983x-71875=0
\]
after factoring the existing \(0,1,\sigma\) roots.
Use its unique real root in \((188/1000,189/1000)\).
This is an exact real algebraic field, not a rounded point.
With \(A_4=X(X-1)(X-\sigma)(X-x)\), choose
\(y=J_H(XA_4)/J_H A_4\), so the original old \(K_5\) satisfies
\(J_h K_5=0\). The \(y\)-row receives the strictly earlier
\(x\)-contrast with actual normalized tap
\[
       \frac{JP_*(y)+yJ_5(\rho y)}{P_*(x)} .
\]
Every original pivot used in these operations is nonzero.

The old decoder \(D_{12}\) is the true eleven-row degree-five
decoder plus \(K_5/K_5(h)\) times the new \(h\)-coordinate
contrast. The equality \(J_hK_5=0\) makes the actual old incoming
row exactly \(J_hD_{12}\), so all three true primitive
differences \(L_x,L_y,L_h\) vanish at \(h\). The replay verifies
the old equations as full coefficient rows, including
\(L_h=(JK_5-K_6/6)/K_5(h)\), and all six two-column lower
response minors are nonzero. The original targets at the six
actual old evaluation clocks, verified as coefficients, give
\[
      P_*(x)L_x+P_*(y)L_y=K_6-XJ_5=X(U_5-J_5).
\]
Here \(K_6=(X-h)K_5=XU_5\). Thus this is a genuine lower plane
identity, not an abstract polynomial stand-in for the literal taps.

Two original shape enumerators each check all 85 rooted
profiles through size seven in the exact cubic field.
They verify the old degree-five decoder through six, the two
independent size-six lower directions and the later nonzero
high direction. The first physical origin and evaluated
half-clock are not quotiented or folded. No raw actuator or
higher-order endpoint is asserted.

## Replay

Python 3, SymPy and python-flint (the latter for the pinned old imports).
Set RK_RESEARCH_DIR for an out-of-tree copy.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B ingress.py | cmp - ingress.log
