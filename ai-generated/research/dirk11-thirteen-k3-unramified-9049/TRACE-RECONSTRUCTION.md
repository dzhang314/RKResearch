# Exact reconstruction of two D360 clock parameters by integral traces

The exact characteristic-zero parameters a and p₀ have now been
reconstructed in Q[z]/D360. Their defining quartic and conditional cubic
are checked by **exact integer-polynomial divisibility**, after clearing
denominators. This avoids a dense computation with rational polynomial
inverses or heuristic reconstruction of individual fractions. The
remaining ghost parameters and exact order conditions are separate.

## Integral traces from modular coefficients

Write f(X) = D360(X) = Σ cᵢ Xⁱ and d = 360. For each root z of f
the partial prefixes

    B_i(z) = c_d z^i + c_(d−1) z^(i−1) + … + c_(d−i)

are algebraic integers for 0 ≤ i < d. At a nonarchimedean place
where |z|≤1 this follows from the displayed polynomial. At a place
where |z|>1, divide f(z)=0 by z^(d−i) and use the other terms: B_i
is the negative of a sum of integer multiples of strictly negative
powers of z.

Let β be an algebraic integer in K = Q[z]/f. Represent βf′(z) by the
unique polynomial P of degree <d. Lagrange interpolation gives

    P(X) = Σ_σ σ(β) f(X)/(X−σ(z)).

Thus the coefficient of X^(d−1−i) is Tr(β B_i(z)), an ordinary
integer. If U bounds every conjugate of |β|, all coefficients of P
are bounded by

    C · U,        C = d · (Σ |c_i|) · (9/5)^(d−1),

using the verified bound |σ(z)|<9/5. Modulo 9049ᵏ the whole quotient
computes every coefficient of P modulo 9049ᵏ. As soon as
9049ᵏ > 2CU, centered integer lifting is unique. Reconstruct β=P/f′(z);
there is no rational-guessing step.

## Choice of the integral multiples

Let t be the verified 205-bit integer making t z integral. Write
Q(Y) for the raw Jacobi quartic (without its monic scaling), and
ℓ=132 z⁵ J₄(z) for its leader. Multiplication by t⁹ makes every
coefficient integral. A root of an integral polynomial becomes
integral upon multiplying by its leading coefficient, by rescaling
to a monic equation. Thus β_a=t⁹ℓ·a is integral. Cauchy's bound
for the unnormalized quartic gives

    U_a = 2 t⁹ · 53088 · (9/5)⁹

as a bound for both |σ(β_a)| and |σ(t⁹ℓ)|. The cleared conditional
cubic in p₀ has leading coefficient 2ℓ before rescaling, z degree
at most 9 and a degree at most 3. Multiply it by t⁹(t⁹ℓ)³ to make
all coefficients integral. Consequently β_p = 2t³⁶ℓ⁴·p₀ is integral,
and its conjugates are bounded by

    U_p = 2 t⁹ · 2247048 · (9/5)⁹ U_a³.

The payload gives the integer coefficient lists of
P_a=β_a f′ and P_p=β_p f′. Thus the two roots are represented by

    a  = P_a / (t⁹ ℓ f′),
    p₀ = P_p / (2t³⁶ ℓ⁴ f′).

The denominators are units at the chosen place. The code also
multiplies out the root equations over Z[z] and checks that the
cleared polynomials are exactly divisible by f. The residues agree
with the pinned cofactor seed. Simple-root uniqueness distinguishes
the desired branch from other roots.

For future work the same argument bounds the needed precisions for
r and s. With U_z=9/5 and the coefficient bounds from clock-height.py,
successive integral leading coefficient scales give the conservative
bounds

    U_r = 2 t¹⁸ · 100834120317888 · U_z¹⁸ U_a⁶ U_p⁷,
    U_s = 2 t¹⁸ · 581451890152320 · U_z¹⁸ U_a⁶ U_p⁷ U_r.

The sufficient trace thresholds for a, p₀, r and s are respectively
235, 662, 5,215 and 10,339 digits. Only a and p₀ are reconstructed in
this packet. The latter two numbers are certified sufficient
precisions, not a report of attained ghost lifts or an order proof.

## Replay

With Python and `python-flint==0.9.0`:

    python3 -B reconstruct_a.py 768 --p0 --output /tmp/clock-numerators.json
    cmp clock-numerators.json /tmp/clock-numerators.json

This is an exact arithmetic certificate, not a new native Lean theorem.
