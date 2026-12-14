"""Replay the shorter pairs using the existing exhaustive literal verifier."""
from hashlib import sha256
from math import factorial, gcd
from pathlib import Path
from subprocess import check_output, run
from sys import executable
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
# (order, stages) -> (common denominator, SHA256 of deterministic JSON) by grid.
PAIRS = {
    (13, 28): [
        (63108149635365825844864236060394560000000,
         "878e5e7ebe6f513aeaa3fec31579859da0dd31fc41f38adb3ae4e1ca2c6fd4cf"),
        (76728555216729869827296596299340936819165568000000,
         "fe5fbf8b932c6614e0750c185179108fa10c82fbd595137ca7cfbe47b634dc8f"),
    ],
    (14, 31): [
        (834155253846235310480960446874856960000,
         "d69824d260ec40a215ef5813fd4fad3ca2e2dc41aa177a5b79be540098aa0bb3"),
        (1682474566943325550559387075745862069900800000,
         "6bd6f8f2c8bcbc5014a47116ebe66782444111565b9da2280d8a451dc4acbaf9"),
    ],
}


def replay(path):
    for (p, s), rows in PAIRS.items():
        tag = f"{p}-factorial-{s+1}"
        witness = BASE / f"order-{tag}" / f"witness-{tag}.json"
        for grid, (den, digest) in enumerate(rows, 1):
            body = check_output([executable, "-B", BASE / "projected_middle.py",
                                 str(p), "--grid", str(grid)])
            if sha256(body).hexdigest() != digest:
                raise ValueError(f"unexpected literal at order {p}, grid {grid}")
            path.write_bytes(body)
            run([executable, "-B", BASE / "verify.py", str(p), "--all",
                 "--stages", str(s), "--literal", path, "--witness", witness,
                 "--localized-at", str(den)], check=True)
        common = gcd(*(d for d, _ in rows))
        if factorial(p)**4 % common:
            raise ValueError(f"uncovered denominator at order {p}")
        print(f"order {p}, {s} stages: denominator gcd {common} divides ({p}!)^4",
              flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as work:
        replay(Path(work) / "tableau.json")
