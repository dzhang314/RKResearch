# Exact ordered-distinct affine-cardinal obstruction

This is the independent integer arithmetic for a shorter all-raw ERK12 rank-one zero-numerator test. It is not a native order or tableau theorem. See the reduction below and the exact replay. No good-reduction hypothesis on characteristic-zero roots is used.

Write s = 132 alpha and t = 132 gamma for two distinct roots of the fixed scaled monic quintic D. Let Q_t(X) = (D(X) - D(t))/(X - t), with the exact monic synthetic quotient. The corresponding reduced cardinal primitive (after removing the common nonzero 7 X^2 term at actual nonzero roots) is H_s(X) = 30 q0(s) + 20 q1(s) X + 15 q2(s) X^2 + 12 q3(s) X^3 + 10 X^4.

The 4 x 4 matrix M has columns given by degree <4 coefficient vectors of the remainders modulo Q_t(X) of

    H_t, X H_t, (H_s - H_t)/(s-t), X (H_s - H_t)/(s-t).

The divided difference here is an exact polynomial, not a rational calculation. Its determinant is checked by the independent Python checker, using all 24 signed permutations. The two exact integer identities are

    det M = R + Q_t(s) V_0 + D(t) W_0,
    R U + Q_t(s) V_1 + D(t) W_1 = 42447851871560533349358446351033770504039170048000.

The unit cofactor identity follows from computing a rational inverse in the 20-dimensional quotient with monic equations Q_t(s) and D(t), and clearing its nonzero fixed denominator. On actual distinct roots Q_t(s)=0, so det M cannot vanish over any characteristic-zero field. Each of the 20 ordered distinct mod-181 residue components was independently checked as a unit; their product is 8. The floating or residue roots do not substitute for the true roots anywhere in the characteristic-zero application.

At the matrix application, evaluate on the four actual model roots other than gamma. The cubic remainder is determined by these four distinct points. Nonzero det M forbids a nonzero pair of affine polynomials U_0,V_0 with U_0 H_t = V_0 H_s at all four points. The factor s-t is nonzero by distinctness; multiplying rows by the common 7 X^2 or a fixed nonzero primitive normalization is harmless. At the prospective actual penultimate opening both alpha and gamma have a still-clearable constant up to the previous original row. Strict paid advance reads both primitives on the four now-observed fibres, and elimination of their common physical head would give exactly the forbidden equations. The independent structural proof of this implication and the native coefficient binding are separate work, not certified by this packet.

Run from this directory:

    python3 replay.py

No external dependencies are needed for the exact checker. Optional deterministic regeneration `python3 derive.py` uses SymPy; it took 1.31 seconds and reproduces certificate.json. The replay verifies the determinant expansion, both polynomial identities, all modular component guards, and the common norm.
