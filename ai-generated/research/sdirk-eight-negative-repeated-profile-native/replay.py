"""Independently replay the negative repeated carrier physical profile and its import audit."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--ancestor", type=Path, action="append", required=True)
for opt in ("source-checkout", "library-root", "lean", "output"):
    p.add_argument("--" + opt, required=True, type=Path)
a = p.parse_args()
P = Path(__file__).resolve().parent
As = [z.resolve() for z in a.ancestor]
C, O, L = (z.resolve() for z in (a.source_checkout, a.output, a.lean))
libs = sorted(a.library_root.resolve().glob("*/.lake/build/lib/lean"))
digest = lambda x: sha256(x.read_bytes()).hexdigest()

for line in (P / "SHA256SUMS").read_text().splitlines():
    h, f = line.split(maxsplit=1)
    assert digest(P / f) == h, f
for line in (P / "DIRECT-ANCESTORS").read_text().splitlines():
    h, scope, f = line.split(maxsplit=2)
    assert scope in ("public", "overlay")
    paths = [C/f] if scope == "public" else [a/f for a in As]
    assert any(z.is_file() and digest(z)==h for z in paths), f
    assert any((a/f).with_suffix(".olean").is_file() for a in As), f

assert len(libs) >= 8
O.mkdir()
generated = O / "generated-negative-projection-data.lean"
witness = O / "generated-even-projection-witness.json"
probe = subprocess.run([sys.executable, "-B", str(P / "even-projection-witness.py"), "--output", str(witness)],
    env=dict(os.environ, RK_NATIVE_DIR=str(C / "RKCert/ReviewedNative")),
    cwd=O, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
assert probe.stdout == (P / "records/even-projection-witness.txt").read_bytes(), probe.stdout
assert witness.read_bytes() == (P / "records/even-projection-witness.json").read_bytes()
subprocess.run([sys.executable, "-B", str(P / "generate_projection_data.py"), str(witness), str(generated)],cwd=O,check=True)
assert generated.read_bytes() == (P / "../../lean/RKCert/ReviewedNative/SDIRK8NegativeRepeatedProjectionData.lean").read_bytes()
R = O / "RKCert/ReviewedNative"
R.mkdir(parents=True)
# Lean stops at the first matching package prefix, so keeping RKCert
# in two Lean path entries shadows ancestor modules. Populate one tree.
extensions = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
for A in As:
    for old in sorted(A.rglob("*")):
        if old.is_file() and old.name.endswith(extensions):
            new = O / old.relative_to(A)
            new.parent.mkdir(parents=True, exist_ok=True)
            if new.exists():
                assert new.resolve()==old.resolve() or digest(new)==digest(old), new
            else:
                new.symlink_to(old.resolve())
env = dict(os.environ, LEAN_PATH=":".join(map(str, [O, *libs])))
for line in (P / "COMPILE-ORDER").read_text().splitlines():
    h, scope, f = line.split(maxsplit=2)
    assert scope in ("packet", "public")
    src = (C if scope == "public" else P) / f
    native = R / Path(f).name
    assert digest(src) == h and not native.exists() and not native.with_suffix(".olean").exists()
    native.write_bytes(src.read_bytes())
    t = time.monotonic()
    log = O / (native.stem + ".log")
    rss = 0
    stop = None
    with log.open("wb") as fp:
        child = subprocess.Popen([str(L), "-j1", "--root=.", "-o",
         str(native.relative_to(O).with_suffix(".olean")), str(native.relative_to(O))],
         cwd=O, env=env, stdout=fp, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            while True:
                pid, st, ru = os.wait4(child.pid, os.WNOHANG)
                if pid:
                    break
                try:
                    m = re.search(r"^VmRSS:\s+(\d+)", Path(f"/proc/{child.pid}/status").read_text(), re.M)
                except FileNotFoundError:
                    m = None
                if m:
                    rss = max(rss, int(m[1]))
                if rss >= 3000000 or time.monotonic() - t >= 30:
                    stop = "resource cap"
                    os.killpg(child.pid, signal.SIGKILL)
                    pid, st, ru = os.wait4(child.pid, 0)
                    break
                time.sleep(.025)
            child.returncode = os.waitstatus_to_exitcode(st)
        finally:
            if child.returncode is None:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
    peak = max(rss, ru.ru_maxrss)
    data = log.read_bytes()
    print(native.name, f"{time.monotonic()-t:.3f}s", f"{peak} KiB", flush=True)
    assert not stop and child.returncode == 0 and peak < 3*1024**2, (native, child.returncode, stop, data)
    if native.stem.endswith("Audit"):
        assert data == (P / "records/lean-axioms.txt").read_bytes(), data
        pairs = re.findall(rb"^'([^']+)' depends on axioms: \[(.*?)\]", data, re.M | re.S)
        assert len(pairs) == len({n for n,v in pairs}) == 12, data
        assert all(set(z.strip() for z in v.split(b",")) <= {b"propext",b"Classical.choice",b"Quot.sound"}
                   for n,v in pairs), data
    else:
        assert not data, data
print("PASS: eight new proof modules, one fresh canonical dependency, byte-identical regenerated integer data, exact 12-declaration audit")
