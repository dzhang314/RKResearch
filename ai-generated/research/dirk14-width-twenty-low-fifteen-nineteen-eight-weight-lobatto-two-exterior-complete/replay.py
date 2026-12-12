#!/usr/bin/env python3
"""Apply the checked finite-arithmetic extension to its pinned Lobatto proof."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
import re


BASE_FOLDER = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-lobatto-one-exterior-complete"
BASE_SHA = "09bc43f4245c9c1df9e97c9ed3475c566fa6d8ca6af63b77d0d6ac0031ec2bac"
PATCHED_SHA = "b023ac7bce1fcf8db200d8acf438aed0a69661956d8d7d1416d6cac7946d0fd7"


def apply_extension(data, patch):
    source = data.decode().splitlines(keepends=True)
    lines = patch.decode().splitlines(keepends=True)
    assert lines[:2] == ["--- pinned-base\n", "+++ with-variable-mask\n"]
    pos, cursor = 2, 0
    result = []
    while pos < len(lines):
        match = re.fullmatch(r"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@\n", lines[pos])
        assert match is not None
        old_start, old_count, new_start, new_count = match.groups()
        old_count, new_count = int(old_count or 1), int(new_count or 1)
        start = int(old_start) - int(bool(old_count))
        assert cursor <= start
        result.extend(source[cursor:start])
        cursor = start
        assert len(result) == int(new_start) - int(bool(new_count))
        pos += 1
        old_done = new_done = 0
        while pos < len(lines) and not lines[pos].startswith("@@ "):
            lead, payload = lines[pos][0], lines[pos][1:]
            assert lead in " +-"
            if lead in " -":
                assert cursor < len(source) and source[cursor] == payload
                cursor += 1
                old_done += 1
            if lead in " +":
                result.append(payload)
                new_done += 1
            pos += 1
        assert (old_done, new_done) == (old_count, new_count)
    return "".join([*result, *source[cursor:]]).encode()


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    roots = environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep)
    base = next((f for r in roots if (f := Path(r)/BASE_FOLDER/"replay.py").is_file()
                 and sha256(f.read_bytes()).hexdigest() == BASE_SHA), None)
    assert base is not None
    patched = apply_extension(base.read_bytes(), (here/"variable-mask.diff").read_bytes())
    assert sha256(patched).hexdigest() == PATCHED_SHA
    exec(compile(patched, str(here/"variable-mask.diff"), "exec"), {"__name__": "__main__"})
