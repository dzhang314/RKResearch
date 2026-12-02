# Real DIRK14 M6 (1,2): the actual two-receiver raw-16 zero-weight tail ghost is impossible

**Exact scope.** Original real width-19 order-14 ordinary DIRK
with full \(E_{11}\), original \(M_6\) gain, \((k,z)=(1,2)\),
zero numerical \(bw\) pools and actual \(F_4=U_f\).
Use the
[no-late tail and two-receiver opening](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-two-receiver-pivot/README.md)
with either both-proper or origin-shared \(h=e=2\), \(\theta\)
distinct from both, and the stated actual mismatch and
no-late chronology. This excludes the literal raw-16 extra
tail with **original \(b_j=0\)**, two later proper weighted
receivers, and terminal, for **every real ghost clock**,
including fixed, nongrid, endpoint, and repeated.
The \(b=0\) raw-15 three-receiver case, extra weighted
raws, and the exact five-row ordinary tail are not excluded.
The unrestricted real stage interval is unchanged.

## 1. Measured reverse comparators

Let \(a_0\) be the actual reflected last proper clockwise
value (first nonzero proper row in true reverse order).
It is nonzero. Scale the reflected clock by \(a_0\) and
the true reverse advance by the same \(a_0\):
\(x=(1-c_{\rm forward})/a_0,\ \mathcal N=N/a_0\).
This is just scalar normalization of true relations, not a
physical stage or order change. In this notation the first,
second, and third proper reverse clocks are \(1,b,c\), and
the ghost clock is \(z\). The ordinary weights are denoted
\(v\) in reverse order. The actual prefix through \(c\)
consists of the literal terminal (clock zero), the proper
rows \(1,b\), the actual \(b_j=0\) ghost at \(z\), and the
third proper row \(c\), in that literal order. In particular
\(1,b,c\) are distinct nonzero fixed proper values after
scaling. The parent proves \(z\ne1,b\), \(b\ne2,\,2b\ne1\).
No inequality ordering of them is assumed.

Let \(d^\sharp=\mathcal N(vx^2)-v x^3/3\), the genuine
cubic adjoint rescaled by \(a_0^{-3}\). Put \(D_t=d^\sharp_{i_t}/v_{i_t}\)
at each literal ordinary proper row \(t\). For the measured
first two rows, the parent gives
\[
 D_1=1/6,\quad
 D_b=\frac{b^3(b-2)(z-1)}{6(b-z)(2b-1)},\quad
 X=\frac{b^3/6-D_b}{b-1},\quad
 \delta_b=b/2-X/b .
\]
Here \(X\) is the normalized actual tap from the first proper
into the second in the reflected transpose (including the
ratio of their actual ordinary weights). All its displayed
denominators and \(D_b\) are nonzero. The genuine affine
\(L_4\) with
\(\mathcal N(vx^3)-v x^4/4=d^\sharp L_4(x)\)
satisfies
\[
          L_4(t)=\frac32+\frac{(t-1)(b-\tfrac12)}{z-1}.
\]

We use two additional polynomials of degree at most two,
each paid in the actual \(M_5=dP_2\):
\[
 \mathcal N(vx^4)-v x^5/5=d^\sharp L_5(x),\qquad
 \mathcal N((x-z)d^\sharp)=d^\sharp K_2(x).
\]
The second follows from the actual advances of \(d^\sharp\)
and \(x d^\sharp\), namely \(M_3\to M_4\) and \(M_4\to M_5\).
Its ghost donor is killed **literally** by \(x-z\).
The two proper literal reverse rows and the actual
two-receiver ghost give the following three samples:
\[
\begin{array}{c|ccc}
t&1&b&z\\\hline
L_5(t)&9/5&(X+\delta_b b^4-b^5/5)/D_b&1+b+b^2\\[1mm]
K_2(t)&(1-z)/2&\delta_b(b-z)+X D_1(1-z)/D_b&
        D_1(1-z)/(1-b)+D_b(b-z)/(b(b-1)).
\end{array}
\]
For the ghost samples, use its two actual scaled outgoing
weighted taps \(d^\sharp_j/[t(t-t')]\) at \(t=1,b\).
The terminal is zero-clock with zero cubic, and the ghost's
own diagonal is killed in the \(K_2\) read by its clock
factor (and in \(L_5\) by its ordinary weight zero).
Both degree-two polynomials are now determined by three
distinct actual labels. No higher reverse comparator or
ordinary weight on the ghost is used.

## 2. The actual next proper row gives an undivided contradiction

The scalar input \(p(x)=x(x-1)(x-b)(x-c)\) satisfies
\((\mathcal N(vp))_{i_c}=0\), because all weighted clocks
through this raw are roots and the ghost has \(v=0\).
Therefore the true \(L_4,L_5,d^\sharp\) comparison gives
\[
  \Lambda D_c=B,\quad
  \Lambda=L_5(c)-(1+b+c)L_4(c)+(b+c+bc),\qquad
  B=-\int_0^c p(t)\,dt
    =-\frac{c^3(5bc-10b-3c^2+5c)}{60}.
\]
This is an actual scalar identity including its own diagonal,
without assuming \(D_c\ne0\) or \(\Lambda\ne0\).

Let \(Y_t=\mathcal N_{i_c,i_t}v_{i_t}/v_{i_c}\)
for \(t=1,b,c\), the three actual ordinary-to-ordinary taps
in the third proper row. The terminator clock zero contributes
nothing in scalar degrees one through three, and the ghost
has \(v=0\). Multiply these scalar row moments by \(\Lambda\)
and replace \(\Lambda D_c\) by \(B\). Thus the scaled actual
taps \(Z_t=\Lambda Y_t\) satisfy
\[
 \sum t Z_t=\Lambda c^2/2,\qquad
 \sum t^2 Z_t=\Lambda c^3/3+B,\qquad
 \sum t^3 Z_t=\Lambda c^4/4+B L_4(c).
\]
These are nonsingular on \(1,b,c\) and determine each \(Z_t\)
by the ordinary quadratic cardinals. They do not divide by
\(\Lambda\).

At the same actual row \(i_c\), the true
\(\mathcal N((x-z)d^\sharp)\) equality is
\(\sum Y_t(t-z)D_t=D_c K_2(c)\), because the actual
ghost is killed by \(x-z\), and the terminal cubic is zero.
Multiplying by \(\Lambda^2\) and using the two paid
normalizations produces the necessary **undivided**
residual
\[
 \mathcal R=\Lambda D_1(1-z)Z_1+\Lambda D_b(b-z)Z_b
                 +B(c-z)Z_c-\Lambda B K_2(c)=0.
\]
The exact polynomial calculation below factors it as
\[
 \mathcal R=
 -\frac{
 c^3(b-c)(z-c)^2(c-1)(b^2c+b^2-4bc+b+c)^2
 }{
 200(b-2)^2(2b-1)(z-1)
 } .
\]
Every displayed denominator is an actual nonzero guard
of the parent. The fixed three-clock factor
\(b^2c+b^2-4bc+b+c\) is nonzero for every possible ordered
proper \(a_0,b_0,c_0\), by §3. Consequently \(z=c\) is the
only possible remaining clock. This division by nonzero
fixed factors does not propose that \(z\) lies in a split
residue field. At \(z=c\) the already measured values
\(L_4(z)=1+b\) and \(L_5(z)=1+b+b^2\) give
\(\Lambda=0\) exactly. But \(B\ne0\) at all fixed triples
by §3. This contradicts \(\Lambda D_c=B\) and rules out
the genuine same-clock case too. Every real \(z\) is thus
excluded under the stated raw-16 hypotheses.

## 3. Symbolic and fixed arithmetic certificates

The standard symbolic implementation independently calibrates
\(\mathcal N(d^\sharp)\) and \(\mathcal N(xd^\sharp)\) on
the first two proper raws and the actual ghost and subtracts
the ghost-clock multiple. Direct mode computes \(K_2\)
directly, then uses sparse exact rational-coefficient
polynomials and known factored denominators to verify the
formal factorization by coefficient equality. Both check
the undivided \(\mathcal R\) over three free formal variables;
no numerical fill-in of \(z\) is used.

At \(b=b_0/a_0,\ c=c_0/a_0\), the two fixed nonzero
numerator guards in §2 are the homogeneous polynomials
\[
 b_0^2c_0+a_0b_0^2-4a_0b_0c_0+a_0^2b_0+a_0^2c_0,\qquad
 5b_0c_0-10a_0b_0-3c_0^2+5a_0c_0 .
\]
Both are nonzero for all 120 ordered distinct proper
triples at the three complete split primes in the
exact replay. The fixed monic hull is integral after
division by the unit leading \(429\), has distinct
reduced roots and splits fully at each prime.
Thus the fixed characteristic-zero guards hold in
every root embedding. No unknown tableau coefficient
or nongrid \(z\) is reduced. Exploratory prime 1361
has a modular primitive zero and is not used as a
complete prime for this gate.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

The two modes verify both direct pins, replay the true
two-receiver normalization parent, and check the fixed
guards and formal identity by the two different methods.
The standard symbolic mode requires SymPy; direct symbolic
arithmetic is Python standard library only. No Lean
compiler or numerical approximation is used.
