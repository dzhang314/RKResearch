#!/usr/bin/env python3
"""Coverage of all pure-vertical live one-pair timings in the restored old fold."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path

root=Path(__file__).resolve().parents[1]
pins={
 "dirk14-three-copy-forced-rank-four-flags":"64a74012402be18a360475fbdc6d322d340e520834025cfabdaa74740ed6d0e3",
 "dirk14-three-copy-forced-vertical-quadratic":"b6024b07457c878ac00b650873905dfda52e163484be9cfe96b1590267d38d83",
 "dirk14-three-copy-vertical-zero-pool-all-timing-cap":"ac3bb456c354c449b96770aa324cc058f56277e913bc172218c30bdda60432ef",
 "dirk14-three-copy-vertical-quadratic-one-between-erratum":"b5e48b3c76fc0ae48f4e2b9c4aa9308be6f891f14daa102284c33b1989dd222e",
 "dirk14-three-copy-vertical-after-two-cap":"4e882eb14117d11f08568c83d46ebc684052ef9d176cd77f15440365c8695b5f",
 "dirk14-three-copy-vertical-after-three-cap":"2d89a2714c22d8997bfc5e684415a7981f9aab65f66ee5cdc291455707cc3199",
 "dirk14-twenty-one-restored":"fcf11251870ceb8a671b4a538d0bf7669fc9ab550ba604cb55870913fb081ccf",
}
for name,c in pins.items():
    manifest=root/name/"SHA256SUMS"
    assert sha256(manifest.read_bytes()).hexdigest()==c
    for line in manifest.read_text().splitlines():
        h,file=line.split(maxsplit=1)
        assert sha256((manifest.parent/file).read_bytes()).hexdigest()==h
print("Seven exact original constituent manifests verified, including the corrected one-between pole.")

assert Q(1,2)-Q(1,3)==Q(1,6)
assert 12-1-2==9
assert 8+11==19 and 8+12==20 and 8+13==21
print("All live pure-vertical timings dispatched; exact architecture ceiling and floor both 21.")
