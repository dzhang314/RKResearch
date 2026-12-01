# Exact residual of an earlier reused original clock

This is not an exclusion of the two earlier measured labels or
zero. Let full old pool be Q, reflected clock a, signed total
ordinary weight B, and let eta=A*indicator(Q) in the original
Fin18 coordinates. A quiet fresh repeated block {s,r} has clock
z and normalized taps betaR,betaQ,betaP, nonzero betaR, nonzero
h_r and h_p, and y_p=v different from z. Let gammaS,...,gammaP
be the actual normalized taps of the entire old Q at s,r,q,p.
Define the five early compensators by summing over i.val<=12:

    D_j = sum eta_i*b_i*y_i^(j+1)/B    for j=0,1,2
    E_j = sum eta_i*y_i^j*h_i/B        for j=0,1.

In particular E_j retains original raw donors; it is not divided
by those potentially zero individual b_i. The true terminal
contributions vanish by the separate original y_t and h_t zeros.
The opposite s/r h reads adjust gammaR by kappa*gammaS in
both row identities, but never discard gammaS from the moments.

Set k=gammaQ/betaQ, which is legal: if betaQ=0, the exact
fresh H/YH kernel with nonzero betaR and h_r forces z=y_p.
Subtract k times the fresh covariance from the old one. It
gives (v-z)*(gammaP-k*betaP)*H_p=z*E0-E1, where H_p is the
normalized penultimate h. Subtract the confluent moment
combination to cancel all terms at z. The exact equalities give

    a^2*(a-z)^2 =
      4*D2-6*z*D1+2*z^2*D0 + 2*(v-z)*(2*v-z)*(gammaP-k*betaP).

Use H_p=-v from the strictly signed penultimate read and
multiply by signed B. This writes the necessary nonzero
residual as an original early-coordinate identity:

 B*v*a^2*(a-z)^2 =
 2 sum_{i.val<=12} eta_i*(y_i-z)*
        (v*b_i*y_i*(2*y_i-z)+(2*v-z)*h_i).

Its entire old pool is used to define eta. At the third old
clock the earliest representative is physical 12; strictness
kills eta_i at all i.val<=12 and the independent checked
third-old exit is recovered. At zero reuse the allowed origin
is in Q even if its b is zero. Its own eta_0 is zero, but its
column can feed all later early coords. At reuse of a measured
first-two label, the old pool's earliest allowed representative
is the minimum of its actual same-label peers, not necessarily
the selected ix0 or ix1 if the one extra early row is a repeat.
Only rows strictly after that physical minimum can compensate.

Exact-eight chronology makes the early allowed set exactly
physical origin, the three measured living rows, and one
additional living row repeating zero or one of the first two
measured labels. The first old position matters in the eta
support. Ordinary weighted early terms can still occur at
the measured third living row if the older class is earlier.
H contributes only on an allowed repeated clock or on internal
raw rows of the single marked fresh clock alpha. The latter
is exactly the separate actual marked-raw-support result.
This support information does not delete any of those terms.
