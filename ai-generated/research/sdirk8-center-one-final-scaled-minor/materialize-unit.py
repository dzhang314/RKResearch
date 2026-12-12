"""Substitute the pinned exact Bézout blocks into the pinned Lean template."""
import ast
import hashlib
import json
from pathlib import Path
import re
import sys

stem = "SDIRK8CleanOpeningArchiveVerticalCenter1FinalScaledMinor"
root = Path(__file__).resolve().parents[3]
here = Path(__file__).resolve().parent
lean = root / "ai-generated/lean/RKCert/ReviewedNative"


def checked(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(path)
    return data


def main(path):
    source = checked(lean / (stem + ".lean"),
                     "1fde76b5f1a38554b51a6948aaa02e3cbfc62343d8d9df92033cb493cc214983").decode()
    checked(here / "scaled-receipt.json",
            "774f571f32960beae192bb7f1197fce65e96acc5b55a21584a3546b9b836fce8")
    blocks = ast.literal_eval(re.search(
        r"^def centerOneScaledOmittedMinorCandidateBlocks : List ZP := (.*)$", source, re.M)[1])
    candidate = (json.dumps(sum(blocks, []), indent=2, sort_keys=True) + "\n").encode()
    if hashlib.sha256(candidate).hexdigest() != "8258a3698ce6746ebc156f2dc2acc1e357441170be2dd6dc2cfadc5d38bfe483":
        raise ValueError("wrong scaled candidate")
    receipt = json.loads(checked(here.parent / "sdirk8-center-one-candidate-unit-audit/receipt.json",
                                 "4f73fe01795271ab901c2599f85e2e32cb6dc4f14a9829802de8143aba1e3f37"))
    text = checked(here / "unit.template",
                   "a8fc9079b0eb156f0ec494360ea4fc8930edd042a60b0a60e336055096b31296").decode()
    for key in ("inverse_blocks", "modulus_multiplier_blocks", "signed_carry_blocks"):
        token = "@@" + key.upper() + "@@"
        blocks = receipt[key]
        if text.count(token) != 1 or not all(isinstance(b, list) and all(type(n) is int for n in b) for b in blocks):
            raise ValueError(key)
        text = text.replace(token, repr(blocks))
    data = text.encode()
    if "@@" in text or hashlib.sha256(data).hexdigest() != "e5de0018ce99ac96f31b087c222b8171ec38324b75ce59747e6e86397c0e532f":
        raise ValueError("wrong unit source")
    with path.open("xb") as out:
        out.write(data)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: materialize-unit.py ABSENT_OUTPUT_LEAN")
    main(Path(sys.argv[1]))
