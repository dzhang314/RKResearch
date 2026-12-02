# Nonzero affine primitive determinant on each real shifted-Legendre pair

Let \(a,b,x\) be any three real roots of shifted Legendre six, with repetition permitted. Put \(V=(X-a)(X-b)\) and \(M_k=\int_0^x X^kV(X)\,dX\) for \(k=1,2,3\), interpreted by the exact formal primitive. Then \(M_1M_3-M_2^2\ne0\).

Every root lies in one of the six exact brackets. The portable proof evaluates the normalized interval moments; the real part interprets the bracket arithmetic and verifies the identities \(60M_k=x^{k+1}N_k\). In particular no division by zero or numerical tolerance is used.

The source and fresh importer pass Lean 4.36.0 (2.098s/1.091s), standard axioms only. Replay after the exact portable tape and pinned checked interval soundness library. This is a scalar result and imposes no physical clock chronology on an RK tableau.
