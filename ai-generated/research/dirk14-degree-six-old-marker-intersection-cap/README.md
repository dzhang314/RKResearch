# An old-only top-correction test for a five-dimensional reverse mark space

In the real [disjoint degree-six ten-old/ten-new fold](../dirk14-degree-six-single-branch-fold/README.md) with distinct new sites and live individual new weights, a genuine order-fourteen completion with at least five independent grade-eight marks must satisfy two **old-only** moment identities. For the [fixed changed-scale old bank](../dirk14-degree-six-disjoint-origin-jacobi-old-root/README.md) at $a=103/100$ both fail strictly. This excludes a full completion of that bank with $\dim W_8\ge5$, independently of new site placement, clock signs, scalar attachment, or later causality. It does not exclude smaller mark spaces, changes to the old top correction, or general width-twenty DIRK14.

## The test comes from the actual top-coordinate reads

Retain the old notation: $B$ is the five-copy reflected hull in $X=1-c$, $I\in P_4$ interpolates the **actual** old top defects, $\gamma=k-I$ on the new physical sites, and $W_m=Z_m^\perp$. For genuine order fourteen, $Z_7=BP_1$, $BP_2\subset Z_8$, $\gamma\in Z_8$, and $N^\top W_8\subseteq W_7$. These are the literal fold's actual decoder and unary remainder identities, including the unary child $c^6$ that first exposes the new top correction. The seven true scalar defects $D_0,\ldots,D_6$ annihilate $Z_7$.

The ten live weights $w$ and distinct new sites represent $P_6$ by an injective weighted evaluation map of dimension seven. If $\dim W_8\ge5$, its intersection with those weighted scalars has dimension at least two. Every $p$ in the preimage of that intersection belongs to the true old moment kernel:
\[
        \int B pP_2=0,\qquad \int B (Jp)P_1=0 .
\]
For the first identity use $wp\in W_8$ and $BP_2\subset Z_8$. For the second use $N^\top(wp)\in W_7$ and subtract the actual linear combination of $D_0,\ldots,D_6$ giving $N^\top(wp)-w Jp$. Multiplication by $B$ zeros the five old evaluations, and the original signed rule through degree thirteen pays both degrees ($5+6+2$ and $5+7+1$). The old kernel has dimension two, with exact basis $p_1,p_2$; thus both weighted polynomials belong to $W_8$.

The true folded order-fourteen tests $\Delta_0=\cdots=\Delta_6=0$ come from the original child $c^6$, whose decoder residual is zero but whose top coefficient is one. Taking their linear combination against any kernel polynomial $p$ gives
\[
     0=\sum_{\text{all sites}} b_i I(X_i)p(X_i)
          +\sum_{\text{new sites}} w_i\gamma_i p(X_i)
       =\int_0^1 I(X)p(X)\,dX .
\]
The second sum vanishes because $\gamma\in Z_8$ and $wp\in W_8$; the first is an ordinary polynomial degree at most ten. This test is independent of how the signed new weights or the remaining reverse actions are chosen.

Conversely, for the *linear restore problem only*, if a proposed normalized five-dimensional mark space intersects the seven scalar profiles exactly in the two kernel polynomials and both displayed integrals vanish, there is a unique correction on the ten live new coordinates making all seven $\Delta_j$ zero and annihilating the weighted marks. The functional on the sum of the scalar and mark spaces is prescribed by $p\mapsto-\int Ip$ on scalars and zero on marks. It is well-defined by the two identities and its domain has dimension $7+5-2=10$. Represent the unique functional by the signed weights times $\gamma$ and put $k=I+\gamma$. This suffices for the original correction moments, not for the rest of the reverse flag.

## Exact nonzero test on the fixed physical old bank

On the ordered five reflected old locations $(1-a,1,1-ar,1-ax,Y)$, the actual old top defects are
\[
              a^7(1/2688,\ 0,\ \delta_r,\ 0,\ 0).
\]
Here $\delta_r$ is the actual nonzero top defect from the original normalized old bank; the appended ninth and tenth are literal pure primitive copies, not freely chosen correction rows. Reflection does not change the coefficient of degree six. The exact changed-bank root replay gives a checked old box and the tuples used to interpolate $I$. On that same box the original integrals have outward bounds
\[
  1.43\cdot10^{-7}<\int I p_1<1.44\cdot10^{-7},\qquad
  3.67\cdot10^{-7}<\int I p_2<3.69\cdot10^{-7}.
\]
Both contradict the necessary true restore identity. In particular the [independent grade-eight head](../dirk14-degree-six-independent-grade-eight-head/README.md) forces five marks under any actual completion (its four $D_2$ pads and independent $D_5-D_2T_5$), regardless of the subsequent reverse rows. Its exact local and scalar-only constructions are not contradicted.

## Replay

With Python, SymPy and python-flint:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The exact old contraction and original old arithmetic are rerun; no midpoint value is substituted into either integral.
