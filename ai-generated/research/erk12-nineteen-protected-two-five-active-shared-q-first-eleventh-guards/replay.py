from hashlib import sha256
from pathlib import Path
import runpy
import sys

p = Path(__file__).resolve().parent.parent
prefix = "erk12-nineteen-protected-two-five-q-first-affine-"
if not (p / (prefix+"marker-singular-nine")).is_dir():
    p = Path.cwd() / "ai-generated" / "research"

rows = {
    "marker-singular-nine": (
        "94fc7e299bf5ee5dc11d20ae25d0cfe87c92248d5d1b39fc84a84f884f5db846",
        "        Mr=-cv(8)*D5(4*T)",
        {13:(3,32),37:(1,1,4,4,9,16)},
    ),
    "marker-singular-ten": (
        "9e4325ed736975cecc41e4794c9963ba4022ac2a92e998aea407d584d8c4ead4",
        "        assert not (scale*T).is_zero()",
        {13:(27,39,164),19:(2,3,5,9,13,26,26,69,77)},
    ),
    "marker-regular-old3-repeat": (
        "731b80658fe241a794e1a9acb03b532bb50548a14da64a7b5f06b86467876277",
        "        assert not (scale*La(R)*La(Z1)).is_zero()",
        {37:(1,2,10,14,31,42,75),53:(1,4,24,146)},
    ),
    "zero-early-determinant": (
        "ac5cdd5aa6c47090d32eab5cdb2d663eca535489d2e8b3eaab3bf6e485884161",
        "    assert not (scale*D(R)*D(X)).is_zero()",
        {43:(1,4,36,169,249)},
    ),
}


def residue_common(prime, degree, a, b, cv, record, exceptional):
    v = sum((cv(d)*a**(i+1)*b**(5-i) for i,d in
             enumerate((-1,20,-120,300,-330,132))),cv(0))
    assert v.is_zero() == (exceptional and degree==1)
    record.setdefault(prime,[]).append(degree)


for key,(sha,needle,expect) in rows.items():
    if len(sys.argv)>1 and key not in sys.argv[1:]:
        continue
    chart = p / (prefix+key)
    raw = (chart / "replay.py").read_bytes()
    assert sha256(raw).hexdigest() == sha
    src = raw.decode()
    exp = key == "zero-early-determinant"
    record = {}
    if exp:
        small = chart / "replay_small.py"
        assert sha256(small.read_bytes()).hexdigest() == "436440d8840aee9f9c8be30d42f6044605723786d9da3989e0cc24acdd99c140"
        runpy.run_path(str(small),run_name="__main__")
    lines = src.splitlines(keepends=True)
    hits = [i for i,row in enumerate(lines) if row.startswith(needle)]
    assert len(hits)==1
    pos = hits[0]
    ind = " "*(len(needle)-len(needle.lstrip()))
    lines.insert(pos,ind+"residue_common(prime,g.degree(),-T*(scale-2*m),m,cv,record,exceptional)\n")
    if exp:
        after = [i for i,row in enumerate(lines) if row.startswith("    wd=3*La(Y)")]
        assert len(after)==1
        lines[after[0]:after[0]] = [
            "    if g.degree()==1:\n",
            "        assert not m.is_zero()\n",
            "        e0=2-scale/m\n",
            "        assert [Z,R,T,X,e0,Psi(e0)] == [cv(i) for i in (39,3,14,12,3,28)]\n",
            "        print('H459 linear place: original marker can vanish; actual Psi(e) residue 28')\n",
        ]
    env = dict(__name__="__main__",__file__=str(chart/"replay.py"),
               residue_common=residue_common,record=record,exceptional=exp)
    exec(compile("".join(lines),str(chart/"replay.py"),"exec"),env)
    assert {n:tuple(sorted(v)) for n,v in record.items()} == expect
    print("active shared eleventh",key,"covered at",expect,flush=True)
