# Mathematical dependencies and replay

The rational lower constructions used for sharpness at row caps four and five are established in [Positive sparse Jacobi mixtures](../rk-positive-sparse-jacobi-mixtures), SHA256 of SHA256SUMS `0d8ca5a9de6ff5cb6a84d44caf70512606e676f05a91b5f89d9fff9151651324`. The independent modulo-four upper proof is self-contained.

The positive output stage-defect argument is also described in [Nonnegative sparse-row bounds](../rk-nonnegative-sparse-row-bounds), SHA256 of SHA256SUMS `7669cf01d58b9accd630ead058c3729092f5d0fcc71c9bfffd76ac05d7371cd2`.

Replay:

    node verify.js > observed.txt
    diff -u EXPECTED.txt observed.txt

No external data, software libraries or Lean compilation required.
