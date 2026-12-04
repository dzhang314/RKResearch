# Two distinct honest split clocks pay three real Beta rows through size seven

A strict fourteen-row real algebraic tableau has **third, fourth, and fifth Beta simultaneously exact through size seven**, all on the same physical rows. Each row is checked on every one of the 85 original trees, by both normalized and independent unscaled recursions. The two genuine and independently usable high directions use honest duplicate stages at two distinct clocks. This differs from the [fixed one-unit-twin architecture](../erk12-honest-unit-twin-causal-veto), whose lone shifted chain cannot pay third Beta at this grade. No ordinary order-twelve construction or unrestricted stage bound is claimed.

## 1. Two honest physical splits and the required scalar projection

Use the published [six-row primitive tape](../erk12-early-live-e-two-mode-inlet) with \(h=1/2,w=2/3,r=1/4\), so the first added clock is \(z=1/3\). After those raw six rows the physical clocks through twelve are
\[
 z,\ r,\ a,\ 1,\ a,\ 1 .
\]
Each added row is pointwise honest through child size four. The last four of these rows have actual size-five amplitudes \(1/7,1/3,-2/7,1/5\), respectively, in the single original size-five source mode. Thus both same-clock twin contrasts vary that real mode, with zero earlier difference. The primitive tape and its actual derivative actuators at \(w,r/h\) construct these rows; their \(L,K\) control determinant is nonzero. The mode at \(z,r\) is fixed by the earlier tape, not fitted afterward.

Let \(N=X(X-z)(X-r)(X-a)(X-1)\) and \(P_j=\ell_j N\). The new scalar \(x\) at stage thirteen must activate a missing polynomial direction. Paying both future upper adjoints on that direction requires
\[
 \ell_4((X-x)N)P_6=\ell_5((X-x)N)P_5,\qquad
 \ell_3((X-x)N)P_6=\ell_5((X-x)N)P_4 .
\]
Eliminating \(x\) gives \(P_3P_5P_6+P_4P_5^2-2P_4^2P_6=0\). The construction uses the small positive root of
\[
 15279 a^3-9060a^2-1523a+176=0
\]
in a guarded rational sign-change interval; the formula \(x=1+P_5P_6/(P_4P_6-P_5^2)\) then pays both projections exactly. Here \(a\simeq0.08148809\) and \(x\simeq0.32543067\). The final clock is \(y=83/100\).

## 2. The actual lower and higher adjoints

The first thirteen physical rows have six distinct scalar sites. The degree-five scalar cardinals for \(\ell_5,\ell_6\) and an actual split at the unit twin make two true rows through six; the current displayed member keeps their second-\(a\) coefficients zero. The arriving amplitude at \(x\) is \(-1/8\). To append at \(y\), use the real guarded leaf transfer for fifth Beta and solve the strict primal row so that its literal adjoint is the true sixth-Beta row on thirteen. This pays every original fifth-Beta profile through seven.

For the fourth- and third-Beta candidates on width fourteen, the degree-six scalar cardinals on the seven pooled clocks are unique. Split each mass using the two true physical contrasts, at \(a\) and at 1. Their actual marked moment matrix has columns proportional to \((1,a)\) and \((1,1)\), with nonzero factors given by the two measured differences in the size-five primitive. Solve for zero \(H\) and \(CH\) moments. No unaries are being assumed from this calculation: those two marks concern the roots involving one size-five child, while all smaller children are honest.

The remaining high payment is the original unary over each size-six input. Change only two early rows, physical 12 and 13, by taps null through the actual size-five profile space on their own preceding rows. Rebuild the last fifth-Beta adjoint after those two changes. For a target row \(p\), the coefficients of the two perturbations in its actual adjoint are
\[
 p_i-p_{14}q_{5,i}/q_{5,14}\quad (i=12,13).
\]
The two by two matrix for \(p_4,p_3\) is nonzero in the exact algebraic field (determinant about \(-1.86033\cdot10^{-5}\)). Solve it on the true size-six inputs. The resulting two correction targets are in the actual spaces on the first eleven and twelve preceding rows; exact linear solves produce them and verify that they annihilate every smaller input. This is the independent causal direction absent from the one-unit split. Reconstruct the final row and check the 85 profiles separately for each of \(\ell_3,\ell_4,\ell_5\).

## Replay

Use Python 3 and python-flint with RK_RESEARCH_DIR set to the published research directory. The parent tape file is hash-pinned. All equalities are checked in the exact rational polynomial quotient evaluated at the guarded real root.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
