# Real DIRK14: no genuine sixth on the fifth linear-factor fibre

**Scope.** Use original real width 19, full \(E_{11}\), live-pool, twelve-head, escaping-fourth \(M_6(2,2)\) with the proper headed shared carrier, and original weighted inverse carrier raw16. As in the [literal sixth primitive proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-primitive-differences/README.md), impose the two actual fifth zeros \(A_{13,13}=A_{15,13}=0\). Retain raw19, compensate only the earlier actual raw18 pivot. Then raw12 is a genuine new exterior. We exclude the entire following fifth-clock parameter fibre, with **no additional restriction on the actual sixth diagonal**:
\[
                 3(x-1)^2\omega-(7x^2-19x+7)=0 .
 \tag{1}
\]
No general assertion of a zero fifth or sixth diagonal is made. The complement of (1) and the overall 19-stage question are outside this packet.

## 1. A characteristic-zero field from true fifth data alone

The actual third and fourth commutators at the zero-diagonal, no-third-tap fifth give \(v=u+\omega(u-y)\), \(S=\mu v p_4(v)/H,\ H=u-y-\alpha(v)\ne0\), and
\[
 B_v=S-L(v)=-\frac{(1+\omega)NS}{u(u-x)(v-1)(v-y)} .
\]
As in the [leading-degenerate zero-sixth parent](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-zero-sixth-leading-degeneracy-exclusion/README.md#2-exact-split-of-the-three-zero-coefficients), equating those two expressions gives \(F(x,\omega)=0\) after the genuine fourth-clock substitution and removal of legitimate nonzero factors. These are earlier physical fifth equations only. We reuse the parent's exact statement that the padded \(\omega\)-resultant of this \(F\) and (1) is proportional to
\[
              (x-2)^4(2x-1)^4(5x^2-14x+5) F_{20}(x).
\]
Neither this resultant identity nor the actual earlier fifth equation assumes any value of the sixth diagonal, so the logical transfer here does not use the parent's zero-sixth exclusion. The first three factors are forbidden by the actual third guard. As \(x\ne1\), equation (1) itself fixes \(\omega=(7x^2-19x+7)/(3(x-1)^2)\). Thus the field is the original characteristic-zero \(\mathbb Q[x]/(F_{20})\) for every possible real embedding. [checks.py](checks.py) uses the same ascending coefficients, checks irreducibility, constructs the true earlier chart rational functions, and independently confirms the physical \(B_v=S-L(v)\) there.

## 2. Three paid minors, with no assumption on the sixth diagonal

Keep the four actual exterior ratios \(B_1,B_y,B_u,B_v\) and the actual interpolated anchored quartic \(f\). The [primitive-differences proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-primitive-differences/README.md) derives the two relations \(B_z W_f(z)=I^2 f(z)\) and \(B_z V_f(z)=I^3 f(z)\) by cancelling the true raw12 diagonal two ways in the compensated degree-six advance. Together with the degree-five \(U\) carrier lift, this gives the literal three minor polynomials in its equation (6):
\[
 \frac{I^2P W_f-I^2 f V_P}{X^2P},\quad
 \frac{I^2P V_f-I^3 f V_P}{X^2P},\quad
 \frac{I^2 f V_f-I^3 f W_f}{X^2P}.
\]
Their divisions are by the actual anchored earlier hull, whose value at \(z\) cannot vanish. Before specialization they need only have degrees at most \(4,5,4\). In the exact \(F_{20}\) field they actually have degrees \(4,5,4\) and joint gcd 1. This includes every simultaneous bracket zero and all finite possible roots \(z\), since no projected ratio was inverted at \(z\). The data use no sixth K4, later taps, or additional sixth grade. There is consequently no actual raw12 in this fifth fibre, whether its diagonal is zero or nonzero.

## Replay

Standard builds each calibrated multiplier by cardinal interpolation, and uses the FLINT rational ground arithmetic when available. Direct uses Newton interpolation and separate expanded signed moment kernels for \(W_f,V_f,V_P\), then original number-field Euclidean division with the Python rational backend. Both auditors check the exact joint gcd over the original characteristic-zero field; there are no split-prime or numeric root inferences.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
env -u PYTHONPATH bash replay.sh direct | diff -u replay.txt -
~~~
