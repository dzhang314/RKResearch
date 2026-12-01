"""Minimal source-only delta to the sharp all-raw common-root original central reduction."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

if len(sys.argv) not in (3, 4):
    raise SystemExit("usage: make_replay_dag.py MAIN_CHECKOUT WORKER_RESEARCH [BASE]")
main, worker = map(Path, sys.argv[1:3])
def git(*argv):
    return subprocess.check_output(("git", "-C", str(main), *argv))
base = git("rev-parse", sys.argv[3] if len(sys.argv) == 4 else "HEAD").decode().strip()
public = set(git("ls-tree", "-r", "--name-only", base).decode().splitlines())
paths = {}
for p in sorted(worker.glob("*/*.lean")):
    if (p.parent / "SHA256SUMS").exists():
        for line in (p.parent / "SHA256SUMS").read_text().splitlines():
            dig, name = line.split(maxsplit=1)
            if name == p.name:
                assert hashlib.sha256(p.read_bytes()).hexdigest() == dig, p
                assert p.stem not in paths, (p, paths[p.stem])
                paths[p.stem] = p
                break

def imports(src):
    return re.findall(r"^(?:public )?import ([.\w]+)$", src.decode(), re.M)

def publication(name):
    suffix = name.replace(".", "/") + ".lean"
    if "ai-generated/lean/" + suffix in public:
        return "ai-generated/lean/" + suffix
    candidates = sorted(p for p in public if p.startswith("ai-generated/research/") and p.endswith("/" + suffix))
    assert len(candidates) <= 1, (name, candidates)
    return candidates[0] if candidates else None

ordered = []
boundary = {}
external = set()
seen = set()
def visit(name):
    if name in seen:
        return
    seen.add(name)
    if name == "Init" or name.startswith(("Mathlib.", "Init.", "Lean.", "Std.", "Batteries.")):
        external.add(name)
        return
    published = publication(name)
    if published:
        data = git("show", base + ":" + published)
        boundary[name] = {"source": published, "sha256": hashlib.sha256(data).hexdigest()}
        return
    p = paths[name]
    deps = imports(p.read_bytes())
    for dep in deps:
        visit(dep)
    ordered.append({"module": name, "source": str(p.relative_to(worker)),
                    "sha256": hashlib.sha256(p.read_bytes()).hexdigest(), "imports": deps})

for endpoint in ("ERK12WidthEighteenCommonOpeningScheme", "ERK12WidthEighteenCommonTwoEventBudget", "ERKNativeCommonCentralEventGeometry", "ERK12WidthEighteenCommonScalarTransition", "ERK12WidthEighteenCommonCentralTwoFalse"):
    visit(endpoint)
print(json.dumps({"version": 1, "baseline": base, "relativeTo": "ai-generated/research",
                  "lean": {"release": "4.36.0", "commit": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", "mathlib": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"},
                  "projectImportsAlreadyInBaseline": dict(sorted(boundary.items())),
                  "directExternalImportsOfDelta": sorted(external),
                  "orderedSources": ordered}, indent=2))
