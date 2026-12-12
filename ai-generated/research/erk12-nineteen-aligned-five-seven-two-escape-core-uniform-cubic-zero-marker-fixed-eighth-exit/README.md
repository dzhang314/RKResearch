# A zero-marker uniform core with \(v_7=0\) cannot place the fourth cubic read at a fixed root

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core, assume singleton \(d=d_2e_2\), the true uniform pure square \(v^2=vR_3(c)\), zero terminal marker coefficient \(N_1=0\), and \(v_7=0\). Then \(v_8\ne0\) and \(F(c_8)\ne0\), where \(F(X)=XD_5(X)\). Thus the eighth clock is neither numerical zero nor any of the five fixed interior Lobatto labels. No restriction at the terminal numerical label \(1\) is meant by this statement. This is a scoped original-coordinate exclusion, not a new unrestricted bound or Lean-native certificate. Real ERK12 remains **19–20**.

## 1. Fixed old rows and the actual two-raw system

Use \(t=c_3\) and the normalized arrays \(X=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\) from the [corrected seven/nine proof](../erk12-nineteen-aligned-five-seven-two-escape-core-uniform-cubic-zero-marker-seven-nine-corrected/README.md). With \(S=X_6\), the true clocks on physical3–7 are \(1,2,2,S,S\), their \(V\)-reads are \(1,-4,0,S^2(2-S),0\), and the normalized \(W\)-reads and original five-input inverse are those of that proof. Positions 5 and 7 have nonzero \(W\), are distinct, and have \(V=0\). Since \(N_1=0\), \(c_5=2t\) and \(c_7=tS\) are distinct nonzero fixed interior roots. The earlier Hermite cutoff and exact inverse give \(V_8\ne0\), with \(r=X_8\notin\{1,2,S\}\), independently of the ordinary weights. If \(V_9=0\) the restored seven/nine theorem already gives a contradiction. Thus it is enough to consider \(V_9\ne0\), and write \(y=X_9\).

Denote the chosen scalar cubic normalized fit by
\[
 \mathcal V(X)=A(X)+\kappa J(X),\quad
 A(X)=X^2(2-X)-\frac4{2-S}(X-1)(X-S),\quad
 J(X)=(X-1)(X-2)(X-S).
\]
This matches the three actual nonzero \(V\)-values at \(1,2,S\) for every \(\kappa\). Both \(V_8=\mathcal V(r)\) and \(V_9=\mathcal V(y)\) are nonzero. The true scaled marker \(\mathcal M(X)=v_3 M_3(tX)\) has \(\mathcal M(1)=F(t)\), and \(\mathcal M(2)=\mathcal M(S)=0\) because those two raw clocks have a paired zero-\(V\) fixed stage. On every raw \(V\)-site the exact marker reads \(F(tX)=\mathcal V(X)\mathcal M(X)\).

Here are the actual grade-six equations used to eliminate a distinct ninth raw clock. The old five-input inverse reconstructs the base advance \(I_f(z,v)\) of each \(f\in\{X^5,X^2V,W\}\), and the base \(W_0(z,v)\) of the true driver \((X-1)V\). Its scalar primitive is \(s_f(z)\in\{z^6/6,0,0\}\), and the true affine \(W\)-coefficient \(L_f\) is calibrated from physical5,7. Let \(P_{2,f}\) interpolate the true cubic-head multiplier on old raw sites 3,4,6 alone. Define
\[
 D_f(z)=
 \frac{I_f(z,\mathcal V(z))-s_f(z)-W_0(z,\mathcal V(z))L_f(z)
                      -\mathcal V(z)P_{2,f}(z)}{J(z)} .
\]
This division is exact by the three known raw reads. For the driver's actual input at donor8 use \((r-1)\mathcal V(r)\), not its advance. Specifically let \(\widehat E_f(r;y)\) denote its original donor correction for \(f\) minus \(L_f(y)\) times the analogous correction for the driver, using the old five-input interpolation. For \(f=W\) the actual \(f\)-read is \(W_0(r,\mathcal V(r))\), as usual. The quotient \(E_f=\widehat E_f/J(r)\) is exact as a polynomial because the three old raw donor statuses are reproduced by that interpolation. No factor is removed at an actual new \(r\) unless already nonzero.

The true cubic-head multiplier is \(P_{2,f}(z)+D_f(r)J(z)/\mathcal V(r)\), from its fourth read at 8. Hence, when \(y\notin\{1,2,S,r\}\), the three actual equations at ninth are equivalent to a common scalar coefficient of the two vectors
\[
            N_f(r;y)=\frac{D_f(y)\mathcal V(r)-D_f(r)\mathcal V(y)}{y-r},
                   \qquad E_f(r;y).
\]
More precisely they imply \(N_f+\alpha E_f=0\) with the same unknown \(\alpha=N_{9,8}\mathcal V(r)J(r)/[(y-r)J(y)]\) for all \(f\). The numerator defining \(N_f\) is divisible by \(y-r\) identically. The polynomial degree caps in \((y,\kappa)\) are \((2,2)\) for \(N_f\), \((1,1)\) for \(E_f\). The replay verifies these exact facts using the input correction, and in particular that the first component is
\[
 E_{X^5}
 =-\frac{r[-3S^3-3S^2r+5S^2y+11S^2+15Sr-20Sy-10S-20r+20y]}
                 {3S^2-15S+20}.
\]

## 2. A nonzero fixed eighth clock is impossible

Suppose \(c_8\) is one of the other three interior fixed labels, so \(r\ne0,1,2,S\). Then \(\mathcal M(X)=m(X-2)(X-S)(X-r)\) with \(m\ne0\), fixed by \(\mathcal M(1)=F(t)\). The complete fixed tuples below verify \(F(t)\ne0\) at a good place. Consequently \(Z(X)=F(tX)/\mathcal M(X)\) is a fixed cubic, with \(Z(1)=1,\ Z(0)=0\). At ninth one must have \(\mathcal V(y)=Z(y)\). The case \(y=0\) would give \(V_9=0\), already excluded. A repeated nonzero raw clock \(y\in\{1,2,S,r\}\) has its \(V\)-read fixed by uniformity, and the padded earlier row is an actual solution to the same equations. At each fixed tuple the first corrected donor coefficient \(J(r)E_{X^5}\) is nonzero for each such \(y\); the only extra tap is therefore uniquely prescribed by the original grade-six equation. The old five-input inverse and the row sum then restore the padded earlier row, a contradiction.

For a new \(y\), solve \(\kappa=(Z(y)-A(y))/J(y)\); exactly cancel \(y-1\), giving a polynomial numerator of degree at most two over \((y-2)(y-S)\). Substitute into the three minors \(N_iE_j-N_jE_i\) and clear the cube of this denominator. The resulting three polynomials have degree at most nine. Each is divisible by \(y(y-2)(y-S)\) in characteristic zero:
* At \(y=0\), the substitution has no pole and \(\mathcal V(y)=Z(0)=0\); the base reconstruction and all scalar primitives are zero at \((X,V)=(0,0)\), so \(N=0\).
* At \(y=2,S\), after clearing the cube of the denominator only the coefficient of \(\kappa^3\) can contribute. The replay checks the exact symbolic identity that each such coefficient is zero at those two old labels, before any prime reduction.

The remaining polynomial degrees are at most six. At the fully split good prime 1609 all sixty complete fixed tuples give the full sextic degrees and constant gcd of the three deflated polynomials. A surviving coefficient of degree six makes any actual common root integral at a place extension; it would contradict the residue gcd. The old factors are already known to be forbidden for a new \(y\). This proves the entire nonzero fixed-clock exit.

## 3. Numerical zero as an eighth raw clock

Now \(r=0\) and \(V_8\ne0\). The marker has a root at zero, so
\[
 \mathcal M(X)=m_0 X(X-2)(X-S),\qquad m_0=F(t)/(S-1)\ne0 .
\]
The ninth repeated raw clocks \(0,1,2,S\) again cannot occur: their fitted \(V\)-value agrees with the actual earlier donor, and the true \(X^2 V\) grade-six test has extra tap coefficient \(2S V_8\ne0\) from donor8, independent of the receiver clock. This identity uses the nonzero driver read \(-V_8\) at raw numerical zero. The old padded row is forced.

For a new \(y\) the true marker allows \(Z(X)=F(tX)/\mathcal M(X)\), a fixed cubic with \(Z(1)=1\), and \(\kappa=K(y)/[(y-2)(y-S)]\) as above. The first donor correction is now zero, so \(N_{X^5}=0\). Dividing by the earned nonzero \(\mathcal V(0)\), the exact symbolic calculation gives
\[
 \frac{N_{X^5}(0;y)}{\mathcal V(0)}
 =\frac{-\Xi(S)(y-2)(y-S)\kappa}{12(3S^2-15S+20)}
       +\frac{B(S,y)}{12(S-2)(3S^2-15S+20)}
\]
where \(\Xi(S)=9S^3-39S^2+50S-12\) and \(B(S,y)\) is the explicit quadratic in the replay. Consequently \(-\Xi(S)(S-2)K(y)+B(S,y)=0\) is a fixed quadratic condition on the next raw clock. At 1609 its leader is a unit, its roots are simple, and it avoids \(0,1,2,S\). The actual scalar cubic values and the actual ninth tap are reconstructed at both roots using nonzero checked denominators. The replay independently reconstructs strict triangular normalized rows through 9 and tests the actual driver and all three grade-six equations there.

For each of these forty ninth-row candidates, test physical10. A zero-\(V\) receiver has clock either zero or one of the five fixed interior labels by the marker. At the three repeated labels the actual two new donor columns have rank two and the old padded row is unique, whereas at each of the three fresh labels the augmented actual grade-six tap matrix has full rank and no solution. For a nonzero-\(V\) receiver the marker polynomial \(F(tX)-\mathcal V(X)\mathcal M(X)\), of degree at most six, has the five previously used raw roots \(0,1,2,S,y\). Its exactly deflated residual has degree one with unit leader, and is coprime to \(\mathcal V\) and the five donor factors at the good place. A repeated raw clock has its fitted old \(V\)-read, and in all five cases the actual tap matrix has rank seven, forcing a padded duplicate. The one new raw candidate fails rank compatibility. Both decisions are checked by the complete original augmented matrices, whose \(W\)-driver row is \((X-1)V\), independently of any residual elimination.

Thus no physical10 is possible, eliminating \(r=0\).

## Replay and scope of lifting

The exact symbolic residual identities use the same genuine old input evaluation as the corrected seven/nine proof. At prime 1609 the fixed \(D_5\) roots \(256,464,805,1146,1354\) are split and simple with unit leader. Each labeled characteristic-zero fixed tuple is therefore covered after extending a place. The unit leading coefficients justify reducing actual roots of the surviving sextic conditions, or the zero-clock quadratic and then the raw10 linear gate. All reconstruction denominators are checked before use, and the residue field extension contains all necessary quadratic roots. There are sixty nonzero fixed eighth-clock cases with three coprime deflated sextics and 240 repeated-nine checks; the numerical-zero case has forty ninth-row candidates with 240 zero-\(V\) and 240 nonzero-\(V\) tenth-row exclusions. No arbitrary tableau entry is reduced before a condition gives integrality.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
