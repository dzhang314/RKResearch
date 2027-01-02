# Two-moment correction without explicitly storing corrected weights

The exact [minimum-absolute-coefficient correction](TWO-MOMENT-REPAIR.md) may require more bits than the nominal storage format. There is an equivalent output formula using the original stored coefficients. For the chosen minimum and maximum abscissae $L<U$, let the corresponding stage slopes be $\mathbf K_L,\mathbf K_U$. Define

$$\mathbf S\coloneqq\frac{\mathbf K_U-\mathbf K_L}{U-L}.$$

Evaluate the step increment as

$$h\left[\mathbf K_L+\left(\tfrac12-L\right)\mathbf S+
\sum_i b_i\left(\mathbf K_i-\mathbf K_L-(c_i-L)\mathbf S\right)\right].$$

The two summands corresponding to the chosen extreme indices vanish identically in exact arithmetic and can be omitted. The formula integrates the affine interpolating function of the stage slopes exactly; the stored output coefficients multiply only the residual from that function. It does not require additional right-hand-side evaluations.

Indeed, expand the sum. It equals the original output plus $r_0\mathbf K_L+(r_1-Lr_0)\mathbf S$, with the defects defined in TWO-MOMENT-REPAIR. By the two-moment identities this is precisely $d_L\mathbf K_L+d_U\mathbf K_U$. The equivalence is coordinatewise and does not require restrictions on the ODE or signs of the tableau. It is certified by `affine_repair_identity` in Lean 4.34.1, 4.36.0 and 4.37.1.

## Actual finite-precision arithmetic

Apply this affine residual output formula to the same 225 order-twelve cases, with the original rounded coefficients and the same arithmetic precision for stage evaluation and output formation. At 1024 bits the affine output agrees with the directly corrected tableau to absolute error below $10^{-280}$ in all cases.

The previous improvement in exact storage error does not translate uniformly into actual computed error. Relative to first-stage anchoring, affine output reduces arithmetic error in 116 cases and increases it in 109. Total error improves in 40 cases, worsens in 32, and ties in 153. Relative to direct output, the corresponding total-error counts are 73, 36 and 116.

Median total-error ratios relative to anchoring are one to reported precision for every non-Euler method at every tested precision. For Euler extrapolation they are .749, 1.103 and 1.00000015 at q24, q53 and q113 respectively. The additional differences, products, and division in forming the affine residual are not free. In this controlled panel the high-order algebraic methods are often insensitive to the correction because their storage-only error is already far below arithmetic error.

This is evidence against adopting two-moment affine output as a default solely on the basis of improved storage-only error. It is an exact representation of the optimal correction, not a per-step guarantee in finite precision. In particular the rounded abscissae used by the arithmetic implementation and exact row sums of the stored matrix need not coincide. This contributes to the measured arithmetic channel.

Reproduce with `python affine_output_probe.py`; the matched observations are in `affine-output-p12.json.gz`.
