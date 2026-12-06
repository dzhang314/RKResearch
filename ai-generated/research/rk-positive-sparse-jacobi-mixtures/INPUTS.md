# Mathematical inputs

This supplement uses these prior independently audited proofs:

- [Nonnegative sparse-row bounds](../rk-nonnegative-sparse-row-bounds), SHA256 of SHA256SUMS `7669cf01d58b9accd630ead058c3729092f5d0fcc71c9bfffd76ac05d7371cd2`.
- [Positive sparse-row mixtures](../rk-positive-sparse-mixtures), SHA256 of SHA256SUMS `5a8d08a2d3a62d60c4d82af8e3899bf43e7386bef8b1abbbc6e1157d058ca2e9`.
- [Quasi-Gaussian lower and orthogonal-norm upper](../rk-positive-sparse-quasi-gauss), SHA256 of SHA256SUMS `71e51d8da05e83169f206b9804b12426bd642b2525d348580becd618a2d2ada7`.

The local positive-mixture and recursive RK construction in README §1 reuses the preceding theorem. The sharp order-ten ERK conclusion for three strict predecessors uses the last input's upper bound. The new finite Jacobi mixture certificates, rational density lemma and common-diagonal perturbation argument do not require reading any external numerical data.

Run:

    node verify.js > observed.txt
    diff -u EXPECTED.txt observed.txt

Uses dependency-free JavaScript with BigInt. No Lean compile, external data download or approximate arithmetic is needed for the verifier.
