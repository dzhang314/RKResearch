# Combining the local error channels: sharp geometric bounds

Let \(\boldsymbol\epsilon_1,\ldots,\boldsymbol\epsilon_4\) be the matched vectors of local truncation, coefficient conversion, input conversion and arithmetic error, in a common physical Euclidean norm (the same reasoning applies after uniform RMS scaling). Their sum is the actual total increment error. Define \(c_i=\|\boldsymbol\epsilon_i\|_2\) and \(t=\|\sum_i\boldsymbol\epsilon_i\|_2\). Then

\[
 \max\left(0,2\max_i c_i-\sum_i c_i\right)\le t\le\sum_i c_i.\tag{1}
\]

The upper inequality is the triangle inequality; for each i the reverse triangle inequality gives \(t\ge c_i-\sum_{j\ne i}c_j\). The bounds are sharp given only the component norms, already in dimension two. Align all vectors to attain the upper bound. If the largest length exceeds the sum of the others, align the others oppositely to attain the lower bound. Otherwise the lengths form a polygon with zero resultant. To see the latter without additional assumptions, induct on the number of prescribed lengths. By continuous rotation of vectors in the plane their possible resultant norms fill a connected interval. The resultant of the other lengths can take any value from their own polygon lower bound to their sum by induction; the largest length lies in that interval. Choose the opposite direction of that resultant. This proves sharpness, including zero lengths and equality cases.

When at least one component is nonzero,

\[
 \frac{t^2}{\sum_i c_i^2}-1
 =\frac{2\sum_{i<j}\langle\boldsymbol\epsilon_i,\boldsymbol\epsilon_j\rangle}{\sum_i c_i^2}.\tag{2}
\]

The left side can be computed from **matched** observed component norms and total norm even when the vectors were not archived. It measures aggregate signed alignment or cancellation. It does not determine any individual inner product, pairwise angle or probability model. In the actual finite archive (2) is evaluated from reported high-precision numerical magnitudes, not claimed as exact recovered vectors.

The familiar root-sum-square aggregation is exact only when the sum of cross inner products vanishes. If an arithmetic error is a random vector with zero conditional mean given the deterministic truncation and conversion errors, then

\[
 \mathbb E\|\boldsymbol\epsilon_1+\boldsymbol\epsilon_2+\boldsymbol\epsilon_3+\boldsymbol\epsilon_4\|_2^2
 =\|\boldsymbol\epsilon_1+\boldsymbol\epsilon_2+\boldsymbol\epsilon_3\|_2^2+
 \mathbb E\|\boldsymbol\epsilon_4\|_2^2.
 \tag{3}
\]

Even this model does not remove the deterministic cross terms among the first three vectors. Deterministic round-to-nearest need not satisfy the displayed probabilistic premise. No canonical universal scalar total-error score follows from separate component magnitudes; one needs either their signed geometry or an explicitly justified distribution assumption. Conversely, if one component dominates the sum of the others, (1) already ensures good approximation by that magnitude. The empirical question is how often the actual benchmark cells are in the latter regime and how much direction matters in the remaining comparable-channel cases.
