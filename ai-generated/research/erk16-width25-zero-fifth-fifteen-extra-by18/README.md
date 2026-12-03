# The genuine full flag puts the fifteen-singleton extra row at stage 18 or earlier

Consider the original strict explicit width-25 order-sixteen chart with
pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\), actual zero fifth fit,
and fifteen numerical reflected seed labels on exactly fifteen physical
singleton seed sites. Work over any field with \(16!\ne0\). For the
unique physical extra row \(e\) with \(d_e=0\) outside the eight
blind axes and the terminal, one has **\(e\le18\)**.
At equality, all six actual taps from \(e\) into its later seed
rows are nonzero. This is a chronology theorem, not an exclusion.

## 1. The original extra axis has grade eight

The [singleton-extra lemma](../erk16-width25-zero-fifth-fifteen-singleton-extra/README.md)
earns \(\xi=y_e\ne0\) and \(b_e\ne0\), regardless of whether
\(e\) is the original origin or shares a numerical clock with
some seed. The original terminal at physical stage 25 has \(y_t=0\).
The
[complete full-eighth band](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives exactly
\[
                   E_8^\perp=dK[Y]_{\le5}(y),\qquad
                   E_9^\perp=dK[Y]_{\le4}(y).
\]
Here \(E_j\) is the full rooted space at grade \(j\) (size minus
one). The individual coordinate axis \(e_e\) annihilates
every element of \(E_8^\perp\), since \(d_e=0\).
Finite-dimensional double annihilation therefore gives the
actual \(e_e\in E_8\), including when the numerical label is
shared with a seed. Thus \(Ae_e\in E_9\) by the actual unary
extension, and
\[
                \sum_{i>e} d_i y_i^k A_{i,e}=0
                                     \qquad(0\le k\le4).     \tag{1}
\]
The inequality \(i>e\) is strict physical chronology.

If there are at most five later seed rows, their numerical
labels are pairwise distinct by the singleton hypothesis.
Equation (1) and Vandermonde independence then force each
individual later seed tap \(A_{i,e}=0\), since those \(d_i\)
are nonzero. The only other later nonblind row is the
terminal, whose \(y_t=0\); blind weights are zero. Hence
\((A^{\mathsf T}(yb))_e=0\). But the original identity
\(d=2A^{\mathsf T}(yb)-y^2b\) gives
\[
                    2(A^{\mathsf T}(yb))_e
                                  =\xi^2 b_e\ne0 .
\]
This is the undivided terminal-only contradiction.
Consequently there are at least six later seed rows plus
the terminal, and \(e\le18\). In particular the earlier
reverse-only lemma's conditional equality at 21 is
vacuous once the complete \(E_8/E_9\) flag is used.

## 2. All six equality taps are genuinely nonzero

At \(e=18\), the seven later positions consist precisely
of the six singleton seed rows at stages 19–24 and the
terminal at 25. Let \(T(Y)\) be the monic hull of those
six later seed labels. The five actual equations (1)
have a one-dimensional Vandermonde kernel, spanned
by their degree-five interpolation coefficients.
Thus a scalar \(\lambda\) gives
\[
                   d_i A_{i,e}=\frac{\lambda}{T'(y_i)}
                                    \qquad(19\le i\le24).
\]
If \(\lambda=0\), the same terminal-only contradiction
already used above applies. Therefore \(\lambda\ne0\),
and all six taps \(A_{i,e}\ne0\) individually (each
\(T'(y_i)\) and \(d_i\) is nonzero).
The next signed moment \(\sum_{i>e}d_i y_i^5A_{i,e}\)
is precisely \(\lambda\), so \(Ae_e\notin E_8\).
In particular \(e_e\notin E_7\), since \(AE_7\subset E_8\).
No nonzero claim for the terminal tap is needed or made.

The proof uses only the paid full flag and actual
singleton support. No sign or characteristic-zero
argument is used.
