# The last early clean row cannot be row 11 in the five-carrier chart

**Result.** In the remaining genuinely quadratic all-active real
\(N=5\) Jacobi chart, the last early clean row cannot be physical
row 11. Combined with the [backward physical support exclusion](../erk11-nonhalf-low-carrier-two-ended/README.md),
the sole remaining placement has the last early clean at physical
row 10, with the second copy of the internal carrier pair in row 11.
This packet does not claim exclusion of that last placement.

## 1. Literal support, and paid prefix weights

Use the [clean-supported interpolation construction and real projection](../erk11-low-carrier-third-clean-closure/README.md).
Write \(0,r,s,u,v\) for the early clean clocks in physical order
and \(\theta,1\) for the two late clean clocks.
The five carrier labels are paired of opposite mass, except
that a prefix sees just one copy of each of the four long pairs.
The early-only pair has both copies in the first eleven.

Let \(B=X(X-r)(X-s)(X-u)\) and \(P=B(\mathcal L(XB)-X\mathcal L(B))\)
from the exact grade-five clean-supported model kernel.
It has an actual stage lift \(\widehat P\) of grade five,
zero on every carrier and equal to \(P(c_i)\) at **every actual
clean row**, late ones included. The simultaneous zero of the two
\(\mathcal L\)-values is impossible by literal prefix injectivity,
as proved in the previous packet.
Thus the only possibly nonzero early donor of this lift is \(v\).

The [two-generator tail](../ERK11-TWO-GENERATOR-ENDPOINT-TAIL.md)
supplies two actual rows \(\rho_1,\rho_2\) supported on the
first eleven and exact through grade six for the scalar weights
\(Z^2(Z-1)^2\) and \(Z(Z-1)(1-(2-1/t)Z)\), respectively,
with \(Z=(1-X)/y\).
Use cleared weights \(W_1,W_2\), equivalent by nonzero scales:
\[
 W_1=Y^2(Y-y)^2,\qquad
 W_2=Y(Y-y)\{ny-(2n-d)Y\},\quad Y=1-X .
\]
Here \(t=n/d\) is the guarded earliest-clock rational formula;
\(d=0\) was already excluded by the exact Jacobi cross.
These weights vanish at both \(\theta\) and 1.

If \(v\) is physically row 11, \(A\widehat P\) is zero on
**all eleven** actual prefix coordinates by strictness.
It has grade six and model \(\mathcal I P(X)=\int_0^X P\).
The two live prefix rows therefore force
\[
 A_i=\int_0^1 W_i(X)\mathcal I P(X)\,dX=0\qquad (i=1,2).
 \tag{1}
\]
There is no assumption about the weights or order of the
remaining tail edges in this step.

## 2. Exact exclusion of row 11

In the genuinely quadratic all-active chart, the forward
adjugate of the common residue relation gives its actual live
functional direction, up to scale, by the earlier Cauchy guard.
The projected smaller factors of that relation have already
been entirely tested and removed by the real root ledger.
Thus \(r\) has the exact irreducible degree-768 factor as
minimal polynomial.

Compute the norm of each separate left side of (1) on the same
ordered Jacobi cover. Both are functions in the triangular
finite algebra over the rational \(r\)-ring with \(R_4(r)\)
inverted, using the same padded pseudo-remainder representation
of \(\mathcal L\). On characteristic-23 reduction, the primitive
degree-768 factor retains its leading degree and remains coprime
to \(R_4\). The two norm remainders modulo it are strictly
nonzero, of degrees 766 and 767. Their computed norms have
degrees 1080 and 1152 in that finite field.

As in the previous phase, this is a nondivisibility certificate
over characteristic zero for a known exact irreducible factor.
A hypothetical exact divisibility, after multiplying by powers
of the live leading \(R_4\), would reduce to the corresponding
divisibility at this paying prime by Gauss's lemma. This contradicts
either one of the two checked remainders. No projected real
width in this profile can have \(v\) at physical row 11.

## 3. The actual row-10/11 cross is weaker

If \(v\) is row 10, the first ten coordinates of \(A\widehat P\)
are zero, while row 11 can receive precisely the real internal
carrier-edge feed \(A_{11,v}P(v)\).
The four long-pair carriers strictly precede \(v\), and the
internal pair cannot lie wholly after \(v\) by the two-ended
cut. Hence physical row 11 is necessarily the second internal
carrier copy in this remaining placement.

Each \(\rho_i\) pools to zero at every one of the five carrier
labels by its five paid \(\delta C^j\) moments for \(0\le j\le4\).
Thus only the internal physical carrier pair can carry nonzero
individual coefficients in the first eleven.
Its scalar clean weights are exactly \(b_j W_i(c_j)\), by
weighted exactness on the five distinct prefix clean sites and
the vanishing of \(W_i\) at the two late clean labels.
Applying \(\rho_i\) to the actual pure \(f\) gives
\[
   (\rho_i)_{11}\Delta f_{\rm inner}=\mathcal L_f(W_i),
\]
where \(\mathcal L_f\) is the actual carrier contribution
\(\langle f,W_i(C)\rangle_{b,\mathrm{carrier}}\) as a linear
functional of \(W_i\). The common difference
\(\Delta f_{\rm inner}\ne0\) by the carrier-pair analysis.
Therefore the necessary proportionality
\[
  \mathcal L_f(W_2) A_1-\mathcal L_f(W_1) A_2=0
\]
uses a single actual row-11 feed. It remains valid when one
or both scalar weights vanish, and is **not** an assertion
that (1) holds in this placement. In particular this packet
does not use the cross as an independent exclusion of row 10.

Run `python replay.py` with `python-flint==0.9.0` and assertions
active, with the previous third-clean packet as a sibling.
The Lean file checks a cleared common-feed identity; it does not
formalize the full tableau or the modular norm.
