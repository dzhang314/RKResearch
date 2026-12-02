# Correction: the full fourth-placement exclusion is withdrawn

The argument in commit `91503a6e` does not establish its full conclusion. In the subcase where the only exterior stage lies between the two signed copies, subtracting their normalized equations cancels the common term in the difference. It does not cancel that term in the individual first-copy equation. The remaining relation is `M1 − X M0 = λ ℓ_j/v_j`, not `M1 − X M0 = 0`. The latter equation was used to eliminate the exterior clock without showing that the remaining term vanishes.

The subsequent exact computations verify polynomial statements under that extra equation, not its necessity for the original tableau. Do not use the interposed-exterior exclusion or the complete fourth-placement join. The guarded cases with two exterior stages, an earlier exterior, or no exterior through the second copy do not use the disputed step. This correction does not change the independently established real DIRK14 interval of **19–21 stages**.

The original arguments, exact arithmetic data, and their checksums are retained in [commit 91503a6e](https://github.com/dzhang314/RKResearch/commit/91503a6ef55bc3b47516fd974009fb637a48a099) for audit. The warning banners on the current README files intentionally do not match the historical README checksums.
