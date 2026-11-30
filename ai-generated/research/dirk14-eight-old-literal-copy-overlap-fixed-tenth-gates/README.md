# Fixed joint ninth: all four candidate tenth labels fail the two true gates

This rules out completion of the specific
[joint scalar-plus-causal ninth](../dirk14-eight-old-literal-copy-overlap-nine-scalar/README.md)
by choosing a different chronological order of its
fixed filler roots. It does not exclude changing any
earned head coefficient or moving the scalar geometry.

On any candidate tenth normalized clock \(t\) keep
the actual first nine rows and their fixed \(U=1+\mu Y\).
Use the first six physical nodes for degree-five
scalar interpolation, with the original low ratios.
The taps on physical rows seven, eight, nine, and
the actual diagonal are the four remaining unknowns.
The prescribed \(g\) read expresses \(h\) affinely
in these four taps. The degree-six scalar read and
the three original \(E_j-t^jE_0\) marked combinations
are four affine equations; the self terms \(d\,t^j h\)
cancel before solving. Their strict determinant
guards hold at each of the four candidate clocks.
Thus these equations uniquely force the actual taps
and the amplitude \(h_{\rm causal}\).

The remaining necessary equations are the original
\(E_0=0\) and \(h_{\rm causal}=h_{\rm scalar}\).
For a filler reflected label \(x=st\) the required
amplitude is exactly
\[
                     h_{\rm scalar}
                      =\frac{xU(t)}{\gamma M_x},\qquad
             M_x=\int_0^1 \frac{\Omega(X)}{X-x}\,dX .
\]
Here \(\Omega\) is the fixed monic fourteen-site hull
and \(\gamma\) is the fixed quartic leading coefficient
in the scalar construction.
Equivalently \(B(x)K'(x)=\Omega'(x)/x\) at any
off-copy new label, regardless of which other filler
is selected as the old copy. Hence all four roots can
be tested, not only the three from the original old-copy
assignment; every legal first unused proper label is covered.

In the actual common-root and quartic boxes the two
signed defects are strictly nonzero at all four roots.
At the closest candidate \(x\approx0.502443\) they are
respectively
\[
      h_{\rm causal}-h_{\rm scalar}\approx3.59609\cdot10^{-4},
           \qquad E_0\approx-4.68914\cdot10^{-9}.
\]
Neither is zero. Other roots are farther from both
necessary gates. The original Hermite restore is
confined to the last reverse row, and cannot change this
tenth-row conclusion. No statement about a moving
joint-ninth family follows.

With SymPy and python-flint:

    python3 -B replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS

Requires the actual scalar-plus-nine packet and its
listed predecessor chain. The inequalities use outward
evaluations of that same certified algebraic fixture.
