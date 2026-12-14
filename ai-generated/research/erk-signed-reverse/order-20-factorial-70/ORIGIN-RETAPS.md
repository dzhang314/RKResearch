# A 69-stage origin-average attempt is impossible, even with 15 later retaps

This is a deliberately freer deformation of the published 70-stage ERK20, not an application of the fixed-feed rigidity theorem. It changes the suffix matrix and the physical weights. It still cannot give **order nineteen**, even with arbitrary real (or other characteristic-zero field) compensation parameters.

## The exact family

Use the physical tableau with SHA-256 172b4074ca84dc5546907eacc434780a980662b1bfaa51c99e6b43ecab2e5e44. Physical stages 54 and 55 are consecutive, both at clock zero, each with weight one, and \(a_{55,54}=1\). Define \(P\) to average these two coordinates, \(Q\) to duplicate the merged coordinate, and preserve all other coordinates. The proposed 69-stage weights are \(\mathbf b'^{\mathsf T}\coloneqq\mathbf b^{\mathsf T}\!Q\), so \(\mathbf b'^{\mathsf T}P=\mathbf b^{\mathsf T}\).

The matrix \(PAQ\) has one induced diagonal entry \(1/2\) at merged stage 54. Delete it and add the same tap to stage 1, whose clock is also zero. The resulting strict matrix is \(A_0\). Now allow *every* later row to move an arbitrary tap from the merged stage to stage 1:
\begin{equation}
 \boldsymbol\lambda^{\mathsf T}\coloneqq
   \mathbf e_1^{\mathsf T}-\mathbf e_{54}^{\mathsf T},\qquad
 A_{\mathbf h}\coloneqq A_0+\mathbf h\boldsymbol\lambda^{\mathsf T},
 \qquad
 h_1=\cdots=h_{54}=0.
\end{equation}
There are 15 free coefficients, in the old rows 56–70. This preserves strictness. All these retaps preserve the clock because \(\boldsymbol\lambda^{\mathsf T}\mathbf1=0\); both source clocks equal zero.

## Why the selected order equations are affine in all 15 coefficients

Start at the genuine grade-ten normalized primitive defect
\begin{equation}
 \mathbf q_{10}\coloneqq10A\mathbf c^{\,9}-\mathbf c^{\,10}.
\end{equation}
It is the difference between the normalized extension of the ten-vertex bush and the eleven-vertex bush. The analogous input for \(A_{\mathbf h}\) is independent of \(\mathbf h\), because \(\boldsymbol\lambda^{\mathsf T}(P\mathbf c)^9=0\). It equals \(P\mathbf q_{10}\): duplication and averaging preserve clock powers, and the diagonal repair moves a tap between equal clocks.

Let \(A\) denote the *word letter* extension, and \(C\) the word letter attaching a leaf at the root. Apply the letters from left to right in the displayed words. Each costs one vertex and acts linearly on the chosen formal tree combination. If the current change from the \(A_0\) profile is \(\boldsymbol\delta=D\mathbf h\), it is supported strictly after merged stage 54. Both \(A_0\) and the fixed diagonal clock preserve that later support, and \(\boldsymbol\lambda^{\mathsf T}\boldsymbol\delta=0\) there. Consequently an extension advances the change by
\[
 \boldsymbol\delta \longmapsto A_0\boldsymbol\delta
             +\mathbf h\boldsymbol\lambda^{\mathsf T}\mathbf v_0,
\]
where \(\mathbf v_0\) is the current \(A_0\) profile; a clock letter multiplies the change by the fixed clock. There is no term quadratic in \(\mathbf h\). Thus every selected scalar equality consists of a row of 15 coefficients times \(\mathbf h\), plus the uncompensated residual.

The 16 words are:

~~~text
A       AA       AAA      AAAA
AAAAA   AAAAAA   AAAAAAA  AAAAAAAA
AAAAAACA  AAAAACA  AAAAACAA  AAAACA
AAAACAAA  AAAACACA  AACAAAAA  AACAAACA
~~~

All these true rooted-tree combinations have size at most \(11+8=19\). If the proposed tableau had order nineteen, its scalar weights in all sixteen would agree with the published tableau. The 16-by-16 matrix consisting of the 15 coefficient columns and the uncompensated residual column has determinant **15 modulo 23**. Every literal coefficient denominator is explicitly checked prime to 23 in the replay; the only additional division is by 2. Hence this is a nonzero determinant over the rationals and over every characteristic-zero field, regardless of the field or denominators of the unknown \(\mathbf h\). Sixteen such affine equalities cannot hold. Already the single word \(A\) has uncompensated residual 10 modulo 23 at \(\mathbf h=0\), a failure of order twelve before any later retaps.

The [standard-library replay](verify-origin-retaps.py) can be run from the repository root. It reads only the pinned tableau blob and checks the fixed 16-row determinant directly, without searching candidates. The result excludes this one averaging and retap family. Different merging pairs, changes to clocks, different compensators, and unrestricted 69-stage methods remain open.
