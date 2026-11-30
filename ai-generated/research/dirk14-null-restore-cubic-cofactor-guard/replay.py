"""Strict failure of the necessary full-grade cubic cofactor condition."""
import runpy
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from types import SimpleNamespace

here = Path(__file__).resolve().parent
with redirect_stdout(StringIO()):
    q = SimpleNamespace(**runpy.run_path(str(
        here.parent / "dirk14-null-restore-scalar-eight" / "replay.py")))
b3 = q.nz(q.m.C[3])
beta = q.nz(q.b0)
top = q.nz(q.e**5 * beta * b3)
print("normalized true cubic C coefficient:", b3.str(17))
print("affine scalar-cofactor slope beta throughout the certified eighth box:", beta.str(17))
print("nonzero physical quartic D5 numerator coefficient:", top.str(17))
