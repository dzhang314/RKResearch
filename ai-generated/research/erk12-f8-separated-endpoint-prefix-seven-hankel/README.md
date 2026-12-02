# The actual first-seven Hankel matrix is invertible, regardless of later origin timing

Use the guarded **one-old** separated F8 topology with an
active reverse origin occurring **after at least seven**
nonzero scalar receivers, a literal silent reverse endpoint
after them, eleven distinct scalar labels in total, live
bare ratios, and zero scalar quadratic defects.
Assume genuine fourth and plain fifth cofactor cutoffs.
Then the first seven true nonzero scalar rows have an
invertible four-dimensional Hankel moment matrix.
This needs no assumption that the separate origin is the
next receiver. It covers both cubic rank cases and arbitrary
signed/exterior scalar labels. It is a structural ingredient,
not the later placement obstruction by itself.

## Actual complementary quadrature reduction

Use physical reverse \(T\) units; hence the two scalar
endpoints are 0 and 1. The eight-row forward and old
constructions are as in the original separation; the
true signed old mirrors cancel on the pure scalar quadrature.
The resulting eleven-node scalar rule is exactly paid
through degree eleven. The true quadrature weight at
\(T_i\) is \(g_i/E_{11}'(T_i)\), with
\(g_i=\int_0^1 E_{11}(T)/(T-T_i)\,dT\),
because the degree-ten cardinal polynomials are exact.
Let \(\gamma_i=g_i/g_*\) for its single nonzero bare
normalization.

Let \(t_1,\ldots,t_7\) be the true first seven scalar
clocks, in physical order. All are nonzero and
nonendpoint. Let \(E_7\) be their monic nodal. Of the
nine total nonendpoint scalar clocks, exactly two
are not in these first seven; write their monic
nodal \(Q_2(T)=T^2-sT+p\). This description works
whether one or both of them precede the final separate
active zero. We have the exact full nodal
\(E_{11}=T(T-1)E_7Q_2\).
Define the prefix moments
\[
                        S_j=\sum_{i=1}^7
                 \frac{\gamma_i t_i^j}{E_7'(t_i)} .
\]
By the true cardinal formula this is
\(g_*^{-1}\int_0^1 T(T-1)Q_2(T) I_6[T^j](T)\,dT\).
For \(j\le6\) the interpolant is the original power.
For \(j=7\) the interpolant differs by \(E_7\);
the resulting term has zero integral because the true
degree-eleven quadrature exactly pays \(E_{11}\), which
vanishes at its whole support. Thus for \(j=1,\ldots,7\)
\[
              g_* S_j=\int_0^1T^{j+1}(T-1)Q_2(T)\,dT .
\]
The integrands have degree \(j+4\le11\). This reduction
does not require positivity of any original scalar
weight or any ordering of the two complementary labels.

Put \(H_{ij}=S_{i+j+1}\), \(0\le i,j\le3\).
None of its columns is zero: otherwise three consecutive
moments \(S_k,S_{k+1},S_{k+2}\) with \(1\le k\le4\)
are zero. But the true combination
\(-g_*(p S_k-sS_{k+1}+S_{k+2})\) is the integral
\(\int_0^1 T^{k+1}(1-T)Q_2(T)^2\,dT>0\).
Its degree is \(k+6\le10\), and the strict sign holds
since the monic \(Q_2\) is not identically zero and
the fixed base weight is strictly positive on \((0,1)\).

## The actual prefix leading equations exclude singularity

On these first seven rows, for \(j=0,1,2\) consider
the actual leading covectors
\[
               \nu_j(v)=\sum_{i=1}^7
                \frac{\gamma_i t_i^j(\mathcal L v)_i}
                     {E_7'(t_i)} .
\]
The pure-old \(d\) and actual \(R,TR,T^2R\) inputs
are earned in both cubic rank cases by the
[actual first-three frame](../erk12-f8-separated-endpoint-after-four-veto).
All these inputs have nominal-zero primitives already
paid with cubic or lower cofactor, and the extra
factor \(T^j\) has degree at most two. Their actual
leading sum therefore vanishes (degree at most
\(3+2=5<6\)). The \(d\)-test kills the effective
old Euler coefficient. The old origin is silent on
the remaining tested inputs, and the separate active
origin is not yet a donor. Hence the true \(\nu_j\)
has scalar coefficients \(\gamma_i N_j(t_i)/E_7'(t_i)\)
for some \(N_j\in P_3\), by the three genuine
Vandermonde moments on \(R,TR,T^2R\).

For each pure primitive on \(T^k\) with \(1\le k\le4\),
the nominal part is \(T^{k+1}/(k+1)\), and its error
cofactor is killed by the same leading sum.
Let \(N\) be the \(3\times4\) matrix of the three
polynomial coefficients, \(L\) the projection onto
coordinates \(1,2,3\) (indexing from zero), and
\(D=\operatorname{diag}(1/2,1/3,1/4,1/5)\).
The true tested equations are exactly
\[
                              N H=L H D .
\]
In particular this uses only the genuine first seven
nonzero rows, no hypothetical row at a separate zero.

Assume \(K_0=\ker H\ne0\).
For \(v\in K_0\), the equation implies
\(H Dv\in\operatorname{span}(e_0)\), where \(e_0\)
is the first coordinate unit vector.
If \(e_0\notin\operatorname{im} H\), this gives
\(D K_0\subset K_0\). The diagonal entries of \(D\)
are distinct, so polynomials in \(D\) give the single
coordinate projections. A nonzero invariant \(K_0\)
would contain a coordinate unit vector, making a
column of \(H\) zero, already excluded.
Thus \(e_0\in\operatorname{im} H\); by symmetry of \(H\),
every \(v\in K_0\) has zero first coordinate.
The same non-invariance argument shows some
\(H Dv\) is a nonzero multiple of \(e_0\), so there
exists \(z\) with \(Hz=e_0\) and \(z_0=0\).

Now the trailing \(3\times3\) block \(G\) of \(H\)
has in its kernel the tails of both \(K_0\) and \(z\).
The latter tail is independent of the former, since
their actual first-row reads are one and zero.
So \(G\) would have rank at most one.
This is impossible in the actual complementary
moment sequence. Rank zero gives
\(S_3=S_4=S_5=0\), contradicted by the same
\(Q_2^2\) test. At rank one, \(S_3=0\) would force
the first row of the real symmetric rank-one
matrix to vanish (write it as a nonzero multiple
of \(u u^\mathsf T\)), again forcing that zero
triple. Thus \(S_3\ne0\); the Hankel rank-one
identities give \(S_{3+j}=S_3 r^j\) for
\(j=0,\ldots,4\), with \(r=S_4/S_3\in\mathbb R\).
The actual pairing in \(G\) of \((T-r)^2\) with
\(Q_2(T)\) is then zero, by evaluation at \(r\).
But its negative multiple by \(g_*\) is exactly
\[
                 \int_0^1 T^4(1-T)Q_2(T)^2(T-r)^2\,dT>0 .
\]
This integrand has degree eleven, uses moments only
through \(S_7\), and is strictly positive in integral
for every real \(r\), including \(0,1\) and exterior
values. No rank-one endpoint is discarded.
Hence \(H\) is invertible on every actual prefix
in the stated topology.

The coefficient landing is therefore
\(N=L H D H^{-1}\). Actual last and penultimate
donor conditions are a separate next calculation.
This theorem makes no claim that arbitrary signed
quadrature moments always give invertible \(H\)
without the actual leading read relation.

## Replay

Requires Python 3 and SymPy.

    python3 -B verify.py | cmp - verify.log
    sha256sum -c MANIFEST.sha256
