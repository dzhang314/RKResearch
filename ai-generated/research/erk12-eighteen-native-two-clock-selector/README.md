# An affine selector for two actual numerical fibres

For an ordinary order-twelve, strict, width-eighteen characteristic-zero field tableau with minimum pure sextic rank six: any genuine numerical grade-five column can be matched on all actual coordinates of one prescribed clock value while vanishing on the entire second prescribed, distinct clock value, without leaving E5. This preserves each actual profile on the whole first fibre, including repeated numerical clocks with unequal head amplitudes. It does not claim arbitrary interpolation of individual coordinates in a fibre, and nothing is prescribed on other fibres.

The selector uses the existing flat forward head, whose length is at least two by the outgoing core gain, to isolate the scalar and head values by affine interpolation and the core by its ordinary invariant mask. It assumes neither nonalignment nor a clock sort or purely raw defect space.

Verified source 6415f1ba, native Lean 4.36.0 (611c117b), Mathlib fc4f59e, default logical limits, -j1 -M2200, 30 s wall cap and workspace TMPDIR. Wall time 2.224s; standard-only axioms propext, Classical.choice, and Quot.sound. One benign unused-simp-argument lint in the successful receipt.
