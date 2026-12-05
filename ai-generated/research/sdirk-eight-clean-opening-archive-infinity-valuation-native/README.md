# Opposite opening is integral, including a nonintegral diagonal

At the chosen first-opening place above 1031 with residue 559, the actual opposite opening of the original clean-source nine-edge order-eight frame belongs to the valuation ring. The previous conditional theorem handled integral diagonal g. This packet also handles g outside the valuation ring: t=1/g is a small integral parameter and the actual clock zero gives the normalized reciprocal clock t^42 S(1/t,u,V)=0.

The native proof reverses only the original integer coefficient lists of the actual clock tensor, with proved diagonal cap42 and opposite cap18. At t=0 it reads the nineteen corner coefficients directly; the actual V^18 coefficient at u=559 is 79 in F1031, with inverse 770. Consequently the normalized clock has a unit leading coefficient over the valuation ring, so every actual V root is integral. The original endpoint retains the exact previous frame/HasOrder8/lower-triangular/common-nonzero-diagonal/clean/source-only/opposite hypotheses and actual first-opening lift/orientation. It does not assume diagonal membership. It does **not** conclude either g or its inverse always belongs to the valuation ring, and it does not exclude a nonintegral diagonal or a full stage count.

The small independent Python audit also regenerates the full normalized t=0 factor 912 V^12(V−1)^3(2V−1)^3 from the original pinned tensor; that full factorization is exact arithmetic only at this stage. The Lean theorem here pays the actual leading coefficient, not the full factorization.

## Replay

Independently replay the pinned conditional opposite-valuation packet. Supply its fresh output overlay to:

    python3 -B replay.py --repo REPO --conditional-packet COND_PACKET \
      --conditional-ancestor COND_BUILD --lean LEAN4_36 \
      --library-root REPO/.lake/packages --output EMPTY_OUT

The verify-only flag checks exact input packet and stock module pins, regenerates the independent tensor scalar receipt from historical Git blobs, and verifies the 10780-object ingress without compiling. The cold replay uses the pinned public serial resource checker, 30 seconds/3 GiB per source, first diagnostic stop; all 25 output artifacts and the exact nine-name standard-only audit are pinned. No prior source, ancestor table or input coefficient data is copied.
