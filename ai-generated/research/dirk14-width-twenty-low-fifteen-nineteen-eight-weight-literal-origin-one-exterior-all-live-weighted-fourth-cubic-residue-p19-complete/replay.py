#!/usr/bin/env python3
"""Exact fail-closed replay of the cubic-degree grouped baseline receipts."""

import csv
import hashlib
import json
import os
import re
import subprocess
import sys
from itertools import product
from pathlib import Path

PARENT=("dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
        "one-exterior-all-live-weighted-fourth-cubic-residue-p19-grouped-baseline")
MANIFEST="4da7bc5ae36a12a114c7f1fd25ea04a706425fc95b4da98cff32f6d26395f211"
SOURCE="8dd09af46024f9a406a1f1f1475abe9a2ae26437fc0239bb98a959dbd06fc20e"
EMPTY="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
CROSS="911e87964602be17dea4e8bd71fcd0a8f5302df4a1ae54e169d935fefbd3addd"
sha=lambda data:hashlib.sha256(data).hexdigest()


def material(here):
    roots=tuple(Path(p).resolve() for p in
                os.environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(os.pathsep))
    folder=next(r/PARENT for r in roots if (r/PARENT/"SHA256SUMS").is_file()
                and sha((r/PARENT/"SHA256SUMS").read_bytes())==MANIFEST)
    for row in (folder/"SHA256SUMS").read_text().splitlines():
        h,n=row.split(maxsplit=1)
        assert sha((folder/n).read_bytes())==h
    assert sha((folder/"baseline.py").read_bytes())==SOURCE
    return folder,roots


def independent_ids():
    ids=[]
    for a,b,c in product(range(19),range(19),range(1,19)):
        if all((((x+a)*x+b)*x+c)%19 for x in range(19)):
            ids.append([a,b,c])
    assert len(ids)==2280
    return ids


def ledger(here,ids):
    with (here/"SLICES.tsv").open() as f:
        rows=list(csv.DictReader(f,delimiter="\t"))
    assert len(rows)==24
    for i,row in enumerate(rows):
        assert int(row["slice"])==i
        assert list(map(int,row["first"].split(",")))==ids[95*i]
        assert list(map(int,row["last"].split(",")))==ids[95*(i+1)-1]
        assert (int(row["parameters"]),int(row["roles"]),int(row["residual_roles"]))==(95,39900,0)
        assert 1<=int(row["group_reps"])<=13300
        assert re.fullmatch(r"[0-9a-f]{64}",row["stdout_sha256"])
        assert row["stderr_sha256"]==EMPTY
    assert sum(int(row["group_reps"]) for row in rows)==67936
    return rows


def save_logs(arch,label,out,err):
    if arch is None:
        return
    # User-selected directory must already exist; never overwrite a receipt.
    for stream,data in [("stdout",out),("stderr",err)]:
        with (arch/(label+"."+stream)).open("xb") as f:
            f.write(data)


def run_checked(folder,roots,args,expected_out,expected_err,label,arch):
    env=dict(os.environ,RK_M5_INPUT_ROOTS=os.pathsep.join(map(str,roots)))
    try:
        p=subprocess.run(["bash",str(folder/"baseline.sh"),*args],
                         cwd=folder,env=env,capture_output=True,timeout=70)
        out,err=p.stdout,p.stderr
    except subprocess.TimeoutExpired as exc:
        out,err=exc.stdout or b"",exc.stderr or b""
        save_logs(arch,label,out,err)
        sys.stdout.buffer.write(out);sys.stderr.buffer.write(err)
        raise
    save_logs(arch,label,out,err)
    if p.returncode!=0 or sha(out)!=expected_out or sha(err)!=expected_err:
        sys.stdout.buffer.write(out);sys.stderr.buffer.write(err)
        raise RuntimeError("exact slice replay mismatch: "+label)
    return out.decode("utf-8").splitlines()


def check_slice(lines,i,ids,row):
    args=[json.loads(s[10:]) for s in lines if s.startswith("parameter ")]
    assert [a["parameter"] for a in args]==ids[95*i:95*(i+1)]
    assert len(args)==95
    assert all((a["covered_roles"],a["residual_roles"])==(420,0) for a in args)
    assert sum(a["group_orbit_representatives"] for a in args)==int(row["group_reps"])
    assert not any(l.startswith("residual ") for l in lines)
    assert any(l.startswith(f"slice complete {i} raw roles 39900 group orbit reps {row['group_reps']} residual roles 0")
               for l in lines)


def main():
    here=Path(__file__).resolve().parent
    folder,roots=material(here)
    arg=sys.argv[1:]
    assert arg==["crosscheck"] or arg==["all"] or (
        len(arg)==2 and arg[0]=="slice" and arg[1].isdigit() and 0<=int(arg[1])<24)
    arch0=os.environ.get("RK_P19_CUBIC_REPLAY_LOGDIR")
    arch=Path(arch0).resolve(strict=True) if arch0 else None
    assert arch is None or arch.is_dir()
    ids=independent_ids()
    rows=ledger(here,ids)
    if arg==["crosscheck"]:
        lines=run_checked(folder,roots,["crosscheck"],CROSS,EMPTY,"crosscheck",arch)
        assert [json.loads(s[10:])["parameter"] for s in lines if s.startswith("parameter ")]==ids[:16]
        assert any("6720 raw roles; 1118 representatives" in s for s in lines)
        print("Crosscheck: 16 parameters, 6720 raw roles, 1118 independent representatives.")
        return
    choices=range(24) if arg==["all"] else [int(arg[1])]
    for i in choices:
        row=rows[i]
        lines=run_checked(folder,roots,["slice",str(i)],row["stdout_sha256"],
                          row["stderr_sha256"],f"slice-{i:02d}",arch)
        check_slice(lines,i,ids,row)
        print(f"Slice {i:02d}: 95 exact parameter identifiers, 39900 roles,"
              f" {row['group_reps']} grouped reps, no survivors. stdout {row['stdout_sha256']}",flush=True)
    if arg==["all"]:
        print("All 2280 degree-three parameter residue orbits, 957600 roles,"
              " 67936 grouped reps: no survivors.")


if __name__=="__main__":
    main()
