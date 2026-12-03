# An exact three-proper Lobatto scalar rule with a literal old bank

This constructs an exact real twelve-row old bank and a degree-
thirteen scalar rule for twenty physical slots on the necessary
[three-proper Lobatto geometry](../dirk14-degree-seven-at-most-three-proper-lobatto/README.md).
The last two measured old clean rows have both original eighth
prints zero. The first appended clean row has both prints live
and actual scalar weight zero. Three proper new numerical groups
have live weights and are represented by seven physically distinct
slots. No new reverse matrix, full tableau, or weighted
Runge–Kutta order is asserted.

## Real old row selection

Use the six actual increasing roots \(a_1,\ldots,a_6\) of the
primitive shifted \(J_6^{(1,1)}\). Set the old scale to
\(\lambda=1-a_6\); it lies between .06412 and .06414. Scale
the first nine canonical old rows and clocks by \(\lambda\).
Use the last two appended clean **reflected** labels \(a_5,a_1\),
in that physical order. Their unscaled old clocks are
\(t=(1-a_5)/\lambda\) and \(z=(1-a_1)/\lambda\).
The unscaled first appended clean clock \(u\) lies in
\((2.46466894,2.46466896)\).

Keep the actual earlier-clean donor correction
\(\epsilon(y,v)\) of the [scaled clean source](../dirk14-degree-seven-nonzero-sixth-scaled-real-clean-bank/README.md).
The original uncoupled two-read output is
\(F(v)=(\rho_6(v),A_o(c^3h)(v))\) in unscaled units.
The actual second appended row must make both readings zero.
Thus the exact condition is
\[
                     \det(\epsilon(u,t),F(t))=0.
\]
Using the actual feature inverse, this is a guarded original
cubic in \(u\), with live factor
\(2t^3 u(t-1)^3(t-u)(u-1)/(99225 C(t))\), \(C(t)=35t^3-60t^2+30t-4\).
The separate isolated \(a_5,a_6\) boxes, outward cubic endpoint
signs and nonzero derivative certify the specified real \(u\).
The second physical row uses the actual nonzero earlier-clean
coefficient \(-F_1(t)/\epsilon_1(u,t)\), where index 1 denotes the
marked component. The cubic gives its separate sixth action
zero. At the last old row the two true earlier-clean donors
give \(\lvert\det(\epsilon(u,z),\epsilon(t,z))\rvert>50\);
the live square pays both literal zeros. All lower original
\(P_5+F_6\) features are compensated in the true causal rows.

The original old \(P_7+F_6\) decoder is live, including the
high coefficient of the actual \(D(c^3h)\). The true first
clean reads are both nonzero. The other measured old sites
at \(X=1,a_6,a_5,a_1\) have zero sixth and marked eighth
prints. An independent outward pass evaluates all 200 literal
old rooted profiles through eight, including the claimed
measured purity through seven and both inherited through eight.
The twelve physical old clocks are separated by more than .0036.

## The actual scalar rule

The numerical nodes \(0,1,a_1,\ldots,a_6\) and ordinary
cardinal weights integrate degree thirteen by the exact
Jacobi orthogonality after dividing by \(X(X-1)J_6(X)\).
Place the masses at \(1,a_6,a_5,a_1\) on their actual old
rows, and zero every other old scalar weight. The first new
slot has \(X=0\); the remaining seven slots use \(a_2,a_3,a_4\)
with multiplicities \(3,2,2\). The replay records one positive
physical split of each numerical mass and independently verifies
all fourteen scalar moments in the original twenty physical
positions. These scalar splits can be changed without altering
the scalar rule; no choice here is claimed to satisfy an
actual reverse action.

## Exact replay

The predecessor is the exact original scaled earlier-clean
source, used for the lower feature inverse and real solver.
The proof uses only rational polynomial identities, strict
outward pivot and root checks, and the original literal
rows. No numerical convergence report is used as existence.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
