# Cut12 no-step-two-outside-L branch (offline algebra)

This is separate from the duplicate {s,r} marked branch. Here
P2 is contained in the allowed dual L, so h, G, and the cubic
seed J have zero allowed mass on every literal clock. Physical
origin is in allowed even if raw. The fresh offunit pool count
gives exactly two pools after Fin index12. Neither entire pool
can fit in the q,p pair, by the native h-or-G mark test. Hence
two distinct fresh pools X,Z open at s=13 and r=14, respectively.
Both have nonzero signed original block weights B_X,B_Z. The r
pool lies in {r,q,p}; it may include q, p, or both. No old-pool
row is inserted into these literal later mass formulas.

Write a,z for the reflected clocks of X,Z and u,v for those of
q,p. Normalize every block-indicator forward tap at j=r,q,p by
b_j*y_j/B_pool, writing beta_j for X and gamma_j for Z. Gamma_r
is zero by strictness because the complete Z pool begins at r.
All three offunit b_j*y_j are nonzero, and both signed block
weights are nonzero; no quantity is normalized by an unproved
denominator. h_j and g_j below are divided by b_j*y_j. Strict
last-column payment gives h_p nonzero, g_p=0, and both h_t and
g_t vanish. For the weighted moment input, y_t=0 is independent
of these latter two cancellations.

The flags pay the following exact equations. Delta_q and delta_p
indicate whether q or p is in Z. Set rho_j to its selected
b_j*y_j/(b_r*z). Thus rho_q*(u-z)=rho_p*(v-z)=0. From h and G
quiet on the complete Z block:

    h_r=-rho_q*h_q-rho_p*h_p,      g_r=-rho_q*g_q.

G quiet on X,Z gives beta dot h=gamma dot h=0. Define the
adjusted pair (Q,P)=(beta_q-rho_q*beta_r, beta_p-rho_p*beta_r)
and d=(1+rho_q+rho_p)*beta_r. Then (Q,P) and (gamma_q,gamma_p)
lie in the same one-dimensional line orthogonal to (h_q,h_p).
The K=A-transpose G original mass on Z is nonzero: G,J are
quiet there and the native four-tail compensation theorem
forbids all G,J,K quiet. Dividing that K mass by nonzero B_Z gives
gamma_q*g_q nonzero. Thus (Q,P)=k*(gamma_q,gamma_p), from the
nonzero gamma_q and h_p. In particular the normalized K mass at
X is k times the normalized K mass at Z.

The sum L+P3 has rank at most four inside W=Ann(E6) of rank
five. Indeed Y,L stability and Y(P3) contained in P4 contained
in W would make all W clock-invariant if L+P3=W. This does not
make L+P3 invariant. Since L has rank three, its quotient
monitored by allowed block masses is at most rank one. Hence
the K and quartic-seed (reflectedStageRow 3) masses have the
same rank-one minor on X,Z. The normalized quartic mass at
X is therefore k times the one at Z.

Use h and J quiet for the first two moment equations and
the quartic rank-one identity for the third. With the selected
clock guards, subtracting the two corrected q,p coefficients
consolidates every moment into d at z plus k times the Z
moments:

    2*d + k*z^2 = a^2
    3*z*d + k*z^3 = a^3
    4*z^2*d + k*z^4 = a^4.

The third residual minus 2*z times the second plus z^2 times
the first is -a^2*(a-z)^2. Since a is nonzero, a=z, impossible
for these distinct fresh pools. This proof uses no scale
separation, no real positivity, and no step-four output
or action; it only uses the inclusion Y(P3) in P4 to
bound the relative rank.
