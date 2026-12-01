# Literal F8/R5 nine-node square and mixed ingress in 20 real rows

An exact strictly explicit 20-stage tableau over the ordered quadratic field
\(\mathbb Q(\sqrt{11})\), with the positive real orientation. It has
**ordinary order exactly nine**, and separately passes the genuine rooted
squares with child sizes \(5+5\) (with and without an extra leaf) and all
mixed roots with child sizes \(5+6\) whose size-six child has all its own
children of size at most four. The latter are high-order tests on a
specific subset, not an ordinary order eleven or twelve claim.
It fails 78 ordinary size-ten conditions. The real order-twelve upper
bound remains 21.

The literal forward bank, based on six actual order-five old rows with
appended endpoint and midpoint, is the F8 of the
[earlier signed mixed test](../erk12-twenty-rough-five-signed-mixed-lock/README.md).
Its decoder is exact through derivative size four. Its genuine prime
source spans, union through sizes \(5,6,7,8\), are respectively
\(K\mathcal P_0,K\mathcal P_2,K\mathcal P_3,K\mathcal P_4\)
in reverse coordinate, where \(K(Y)=Y(1-Y)(2Y-1)\);
a prime source here has no child of size five or greater.
The rational checker uses actual derivatives. In particular all size-five
defects are multiples of \(h(X)=X(X-1)(2X-1)\), and all prime size-six
defects are spanned by \(h,(1-X)h,(1-X)^2h\).

The nine scalar nodes \(Y=(1+z)/2\) have centered coordinates
\[
                 z=0,\quad \pm1,\quad\pm1/3,\quad\pm2/3,\quad
                      \pm3/\sqrt{11}.
\]
Their actual cardinal masses are all positive and exact through degree
eleven, checked directly. Take the reverse four-row cubic bank at
\(0,1/6,1/3,5/6\), with its legitimate invertible quadratic decoder.
Append \(I_{2/3}D_4\) as a literal fifth strict row. Then
\(r_1=5/6,r_2=2/3\) are both actual cubic horizons. The new degree-two
decoder reads precisely the three original old coordinates at
\(0,r_1,r_2\). It is exact through degree-two words, and its true cubic
discrepancies span the single line
\(B(Y)=Y(Y-r_1)(Y-r_2)\). The original clock-prefixed discrepancies
remain multiples of \(B\) at the required caps. The replay binds
all literal words and both horizon reads.

Scalar chronology places the midpoint first and the two nonendpoint
horizons last among seven interior nodes. The endpoints are silent
and placed afterward. The actual strict scalar tap system pays
13 lower linear tests: source spaces of ranks \(1,3,4,5\) are
tested on \(B\mathcal P_3,B\mathcal P_2,B\mathcal P_1,B\)
respectively. At a matched old clock use the positive-minus-negative
old pair correction in the scalar innovation to make the normalized
negative column exactly the scalar column. The two copies of every
literal old row have opposite nonzero masses; their labels do not
indicate signs. Both silent scalar endpoints fold into the actual
forward endpoint rows. This gives **27 raw to 20 distinct strict**
physical rows via five matched old fusions and two endpoint fusions.

In scalar coordinate \(y_j\), for a source \(f\) write
\(k_j^f=C_{f,j}/\lambda_j-I_{1-y_j}f\), where \(C_f\) is the true
weighted column functional of the scalar innovations. Let the three
degree-two decoder coefficient polynomials \(D_i\) be the Lagrange
polynomials at \(z_i=0,r_1,r_2\) and put
\(A_i^f=\sum_j\lambda_j k_j^f D_i(y_j)\).
The actual positive-copy error at \(z_i\) is
\(k_i^f-A_i^f/M_i\), the negative-copy error is \(k_i^f\);
all other old error pairs agree. This follows directly from the
signed normalized transpose and primitive attachment. Thus for any
affine weight \(q\) the true quadratic read of defects \(f,g\) is
\[
 \sum_j\lambda_j q(y_j) k_j^f k_j^g
 +\sum_i q(z_i)\left(-k_i^f A_i^g-k_i^g A_i^f+
                                   A_i^f A_i^g/M_i\right).
\]
For \(f=g=h\), the two necessary reads with \(q=1,Y\) are
linear in the three inverse old masses. Our exact chosen signs are
\((+,+,-)\) in order \(0,r_1,r_2\), with approximate inverses
\((1,122.0871,-2.7659)\); none is zero. After fixing \(C_h\)
and these signs, the two independent prime-six cross reads are
linear in the remaining strict taps. The resulting system has
rank 17 and pays both, retaining all lower tests and both squares.

The old sign is essential to describing this literal fixture; it is
not asserted all raw old masses of this form can be positive. The
new order-nine claim is decided by a distinct full rooted
recursion, not by linear tests. It also checks 45 distinct size-11
squares, 45 distinct size-12 leafed squares, and 99 distinct
size-12 prime-six crossed roots on the merged tableau.

Run python3 -B starter.py and sha256sum -c MANIFEST.sha256.
This uses the linked previous F8 rational helpers and SymPy.
All computation of the tableau and root reads is exact; floats
in the replay display magnitudes only. No Lean proof is claimed.
