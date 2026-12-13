# Signed error from inexact Runge–Kutta stage solves

Two exact one-step diagnostics isolate a mechanism not addressed by adding more exact-RHS smooth ODEs: a state-dependent approximate solve inside each stage. These are contextual tests, not new intrinsic tableau scores.

- [Linear heat equation](heat/README.md): classical RK4 and 3/8 have identical exact-RHS steps and identical steps under any common fixed linear approximation. With one zero-start CG iteration per stage, at step size 2 the method with less isolated inner-solve error has more total error in each of eight nontied comparisons.
- [Conservative rotation with a Poisson readout](rotation/README.md): the fixed-linear Jacobi control preserves the angular readout exactly, although its inner energy error is higher than CG's. At equal inner iterations, a signed tangent predictor ranks RK4 against 3/8 correctly in 34 of 36 frozen settings, versus 28 of 36 for root-sum-square. Root-sum-square is slightly better on the magnitude of the log error ratio.

Both programs use rational arithmetic for the reported comparisons and rigorous enclosures for the exact flow. Displayed norm and log approximations are not exact decimals. The two pilots do not estimate general performance or treat multiple settings of one model as independent ODEs. The useful next comparison is a readout-projected residual against the raw inner residual norm at fixed work, with the same signed propagation in both.

From this directory:

~~~sh
sha256sum -c SHA256SUMS
(cd heat && python3 -I -B -S pilot.py | cmp - expected.txt)
(cd rotation && python3 -I -B -S pilot.py | cmp - expected.txt)
~~~
