# The degree-133 and degree-155 original q-first fibres are impossible

**Result.** In the original real strict width-nineteen ordinary
rooted ERK12 protected two/five late q-first active nonfixed
pole, retain the regular early fits. The degree-133 and
degree-155 factors of the
[direct late projection](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-direct-projection/README.md)
are both impossible in the original tableau. The
second exclusion uses the **genuine separate advance
marker**, not an inference that an original regular
stage must equal a singular nominal stage because
their residues agree. No later pole row or grade-seven
input is used in either exclusion.

Use \(z=c_6/t,\ r=c_8/t,\ x=c_{10}/t,\ t=c_3\ne0\)
and the genuine normalized \(W,M,C_*,\tau,D,K,B_r,B_*\)
from the
[fixed singular exits](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-late-singular/README.md).
The normalized clocks \(0,1,2,z,r,x\) are distinct; the
first pole is at 1 and physical clean9 is at \(r\).
The true grade-six prefix satisfies
\[
       F_1(z,t)=F_2(z,r,t)=A_2(z,r,x)=Z_q(z,r,x,t)=0,
                  \qquad M_{20}(z,r)=H_2(z,r)=0
\]
using the exact polynomials of the
[regular finite-prefix theorem](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-regular-finite/README.md).
The equations apply to the original literal rows
before any later pole peer; no simulated early
regularity or finite-field weight sign is assumed.

## 1. The degree-133 fibre is incompatible with the true r-projection

Use the original \(G_{133}(z)\) from the direct
factorization. At 31 and 41 its degree is preserved
and its reduction squarefree, with factor degrees
\[
       (1,1,3,18,39,71),\qquad (4,14,27,37,51).
\]
Thus the actual algebraic \(z\) is integral over each
prime by the unit leading coefficient. In each
irreducible factor field \(M_{20},H_2\) have their
full original degrees 20,158 in \(r\), and exact
constant gcd. Therefore the original padded
\(r\)-resultant reduces to a nonzero element
at that \(z\). This contradicts the actual common
finite \(r\) before any need to reduce \(r\).
In particular this is not a claim that a nominal
coincident-clock \(r=z\) would force an exact
physical coincidence merely modulo a prime.

## 2. The degree-155 fibre violates the actual independent marker

Now use the original \(G_{155}(z)\) from the direct
factorization, not the earlier hypothesis \(D(x)=0\).
At 31 and 37 it preserves degree 155 and is
squarefree, with factor degrees
\[
       (2,4,5,6,66,72),\qquad (2,8,21,42,82).
\]
In each factor field the following are exact:

1. \(M_{20},H_2\) have degrees 20,158 in \(r\), with
   degree-one gcd. The original \(r\) is integral
   over the \(z\)-place and reduces to that root.
2. The original \(F_1,F_2\) have degree five in
   \(t\), with degree-one gcd. Hence the actual
   \(t\) is integral and its unique reduction is
   determined. \(A_2,Z_q\) have degrees two and
   three in \(x\), with degree-one gcd, giving
   the integral actual \(x\) in the same way.
3. Although the reduced formal \(D(x)\) vanishes
   in the checked fibres, we do **not** divide by
   that value or infer a characteristic-zero
   singularity. The separate literal \(Aw,A(C^2v)\)
   advance, from actual physical9 to clean10, gives
   \[
      M_r=-B_*(r)/D(r),\qquad
      W_x=\frac{K(x)^2}{2[C_*-(x-r)\tau]}+5B_r(x).
   \]
   It is valid also in the original regular case:
   it follows from the genuine
   \([C_*-(x-r)\tau]M_x=K(x)^2/2\), where
   \(K(x)\ne0\). All divisors here, including the
   original \(D(r),M_r,C_*-(x-r)\tau\), are
   explicitly checked as units in each place.
   So the independent exact clean10 marker
   \[
          xD_5(xt)+\tfrac32(x-1)W_xD_5(2t)=0
   \]
   can genuinely be reduced there. Its computed
   norms are respectively
   \((6,2,18,13,26,29)\) and \((20,25,29,14,27)\).
   Each is nonzero, a contradiction.

The leading-unit integrality steps use the valuation
fact that a nonintegral root makes the leading term
strictly smaller in valuation than every other term.
Every equation compared in these places is an
original characteristic-zero identity in the
tableau's coordinates. Both neutral and nonneutral
original weights are retained.

Run `python -B replay.py` with SymPy/python-flint
and the direct-projection sibling. The default replay
obtains the exact \(G_{133},G_{155}\) factors from
that original direct computation, then performs
these degree-preserving checks. No unrestricted
width-nineteen claim or native Lean claim is made.
