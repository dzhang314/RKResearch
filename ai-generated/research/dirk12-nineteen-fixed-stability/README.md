# The literal width-19 DIRK12 scalar stability needs 19 stages

This is an obstruction to preserving the **whole scalar stability
function of this one tableau**, not a lower bound on order twelve.
A different 18-stage tableau may have a different stability function.

For an \(s\)-stage Runge–Kutta tableau, its scalar linear-test stability
function is \(R(z)=1+z\,\mathbf b^T(I-zA)^{-1}\mathbf 1\). The
adjugate formula puts both numerator and denominator degree at most \(s\).
For the factorial-localized nineteen-stage DIRK12 literal,
\(\det(I-zA)\) has degree 17. Multiplying the Taylor coefficients
\(1,\mathbf b^T\mathbf 1,\mathbf b^TA\mathbf 1,\dots\) by that
determinant yields a degree-19 numerator. Both polynomials retain their
degrees and have constant gcd modulo 23 and 31. All denominators are units
at those primes. A degree-preserving reduction with nonzero resultant
certifies that the two rational polynomials are coprime. The reduced
numerator therefore still has degree 19, precluding any smaller RK
realization of this rational function over \(\mathbb Q\) or its field
extensions. In particular the same literal cannot be quotiented over the
factorial localization without altering the stability function.

Replay with
\[
\mathtt{python3\ -B\ check.py\ ../dirk12\mbox{-}nineteen\mbox{-}factorial\mbox{-}paired/tableau19.json}.
\]
The exact rational operations and Euclidean remainders have no external
dependencies. No native Lean claim is made for this separate diagnostic.
