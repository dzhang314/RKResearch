"""Rebuild every new complete equal-opening SDIRK8 proof module against pinned public objects."""
import argparse
import json
from hashlib import sha256
import os
from pathlib import Path
import re
import signal
import subprocess
import time
import sys

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--ancestor", type=Path, action="append", required=True)
for opt in ("source-checkout", "library-root", "lean", "output"):
    p.add_argument("--" + opt, required=True, type=Path)
p.add_argument("--regenerate",action="store_true")
a = p.parse_args()
P = Path(__file__).resolve().parent
A = [z.resolve() for z in a.ancestor]
C, O, L = (z.resolve() for z in (a.source_checkout, a.output, a.lean))
libs = sorted(a.library_root.resolve().glob("*/.lake/build/lib/lean"))
digest = lambda z: sha256(z.read_bytes()).hexdigest()

for line in (P / "SHA256SUMS").read_text().splitlines():
    h, f = line.split(maxsplit=1)
    assert digest(P / f) == h, f
for line in (P / "PUBLIC-ANCESTORS").read_text().splitlines():
    h, f = line.split(maxsplit=1)
    assert any((q/f).is_file() and digest(q/f)==h for q in [C,*A]), f
    assert any((B/f).with_suffix(".olean").is_file() for B in A), f

assert len(libs) >= 8
O.mkdir()
if a.regenerate:
    axis,components,reduced = O/"axis.json",O/"component-data",O/"reduced.json"
    data,columns,small = O/"regenerated-data",O/"regenerated-columns",O/"regenerated-small"
    root_carrier = O/"regenerated-root-carrier"
    source=C.parent/"research/sdirk-eight-repeated-carrier-complete-native"
    exact=json.loads((P/"records/exact-pins.json").read_text())
    options=[
      ("generate-regular-negative-opening-axis.py",[C.parent,axis]),
      ("generate-regular-trace-components.py",[source/"records/negative-circuit-deck.tsv",components]),
      ("regular-trace-reduced-residue.py",[axis,components/"component-data.json",source/"packed-residue-witness.py",reduced]),
      ("generate-regular-reduced-trace-lean-data.py",[reduced,data]),
      ("generate-regular-reduced-trace-column-lean.py",[reduced,components/"component-data.json",columns]),
      ("generate-regular-reduced-trace-small-lean.py",[reduced,small]),
      ("generate-regular-negative-root-carrier.py",[root_carrier])]
    for name, args in options:
        subprocess.run([sys.executable,"-B",str(P/name),*map(str,args)],check=True)
    assert digest(axis)==exact["axis"]
    assert digest(components/"component-data.json")==exact["components"]
    assert digest(reduced)==exact["reduced"]
    assert (components/"SDIRK8RegularNegativeTraceComponents.lean").read_bytes() == (
        P/"../../lean/RKCert/ReviewedNative/SDIRK8RegularNegativeTraceComponents.lean").read_bytes()
    generated=json.loads((P/"records/generated-paths.json").read_text())
    for kind,path in (("data",data),("columns",columns),("small",small),("root_carrier",root_carrier)):
        for name in generated[kind]:
            assert (path/name).read_bytes() == (P/"../../lean/RKCert/ReviewedNative"/name).read_bytes(), name

rows = [line.split(maxsplit=2) for line in (P/"COMPILE-ORDER").read_text().splitlines()]
new_stems = {Path(f).stem for h,scope,f in rows}
assert len(rows) == len(new_stems)
R = O / "RKCert/ReviewedNative"
R.mkdir(parents=True)
# Lean chooses a matching package prefix before testing all files, so
# put the source-hash-checked ancestor objects into one link tree.
extensions = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
for B in A:
    for old in sorted(B.rglob("*")):
        if not old.is_file() or not old.name.endswith(extensions):
            continue
        rel = old.relative_to(B)
        if rel.parent == Path("RKCert/ReviewedNative") and old.name.split(".",1)[0] in new_stems:
            continue  # only freshly compiled objects for this packet
        new = O / rel
        new.parent.mkdir(parents=True, exist_ok=True)
        if new.exists():
            assert new.resolve()==old.resolve() or digest(new)==digest(old), new
        else:
            new.symlink_to(old.resolve())
env = dict(os.environ, LEAN_PATH=":".join(map(str, [O, *libs])))
for h, scope, f in rows:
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
        empty = re.findall(rb"^'([^']+)' does not depend on any axioms$", data, re.M)
        names = [n for n, _ in pairs] + empty
        assert len(names) == len(set(names)) == 26, data
        assert all(set(z.strip() for z in v.split(b",")) <= {b"propext",b"Classical.choice",b"Quot.sound"}
            for n,v in pairs), data
    else:
        assert not data, data
print("PASS: all fresh proof modules and the exact 26-declaration standard-only audit")
