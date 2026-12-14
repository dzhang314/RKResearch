"""Regenerate and independently verify projected tableaux and denominator pairs."""
import argparse
import json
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
    (16, 43): [
        (61664925719889062383132308110281935619675385611214830632960000000,
         "4b5ae1f849eaa73bb2f3b69678c2646b83f873d3188f2900fe9ee19c5cc4622c"),
        (114100673175893116903794404605640673962856690298333593600000000,
         "0c5a031b3dbe6695131096b519a17865c0c158897dbcf63aed744857f6a37d7d"),
    ],
}
UNIFORM_16 = (1048429887298365719347200000000,
              "6cb0110e407c80b997c8d4319fb637980cd1f9b45e55fe1860d175838fa65958")
# Tall and bush order-17 normalized defects; entry zero is the 44-stage literal.
DEFECTS_17 = [
    ("-3090239331421408601088967/641520000", "-5164019/52999225344"),
    ("-1154777320489/5832000", "4467163/9906778275840"),
    ("-114577893616619/306180000", "-414949/6677902393344"),
]


def replay(path, options):
    for (p, s), rows in PAIRS.items():
        if options.order is not None and options.order != p:
            continue
        tag = f"{p}-factorial-{s+1}"
        witness = BASE / f"order-{tag}" / f"witness-{tag}.json"
        cases = list(enumerate(rows, 1))
        if p == 16:
            cases.insert(0, (0, UNIFORM_16))
        for grid, (den, digest) in cases:
            selection = ["--grid", str(grid)] if grid else []
            body = check_output([executable, "-B", BASE / "projected_middle.py",
                                 str(p), *selection])
            if sha256(body).hexdigest() != digest:
                raise ValueError(f"unexpected literal at order {p}, grid {grid}")
            path.write_bytes(body)
            if p == 16:
                tall = []
                for _ in range(p):
                    tall = [tall]
                t, b = DEFECTS_17[grid]
                witness = path.with_name("next.json")
                witness.write_text(json.dumps([[tall, t], [[[]]*p, b]]))
            mode = "--span" if options.span or p > 15 else "--all"
            localized = ["--localized-at", str(den)] if grid else []
            if not grid and (factorial(p)**4 % den or
                             str(den) != json.loads(body)["coefficient_common_denominator"]):
                raise ValueError("unexpected uniform denominator")
            run([executable, "-B", BASE / "verify.py", str(p), mode,
                 "--stages", str(s if grid else s+1), "--literal", path,
                 "--witness", witness, *localized], check=True)
        common = gcd(*(d for d, _ in rows))
        if factorial(p)**4 % common:
            raise ValueError(f"uncovered denominator at order {p}")
        print(f"order {p}, {s} stages: denominator gcd {common} divides ({p}!)^4",
              flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, choices=(13,14,16))
    parser.add_argument("--span", action="store_true", help="use exact spans at all orders")
    with TemporaryDirectory() as work:
        replay(Path(work) / "tableau.json", parser.parse_args())
