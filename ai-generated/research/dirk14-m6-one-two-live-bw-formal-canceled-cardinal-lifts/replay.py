#!/usr/bin/env python3
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from subprocess import run
from sys import argv
assert argv[1:] in ([],["direct"])
here=Path(__file__).resolve().parent
roots=tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
pins=(here/"PINNED.tsv").read_text().splitlines()
assert pins[0]=="packet\tmanifest_sha256"
paths={}
for row in pins[1:]:
    name,digest=row.split("\t")
    assert Path(name).name==name and len(digest)==64
    p=next((root/name for root in roots if (root/name/"SHA256SUMS").is_file()
            and sha256((root/name/"SHA256SUMS").read_bytes()).hexdigest()==digest), None)
    assert p is not None,(name,digest)
    lines=(p/"SHA256SUMS").read_text().splitlines()
    assert lines
    for line in lines:
        h,f=line.split(maxsplit=1)
        assert sha256((p/f.removeprefix("*")).read_bytes()).hexdigest()==h
    paths[name]=p
    print(name,len(lines),flush=True)
child=paths['dirk14-m6-two-two-live-bw-gram-formal-clean-profile']
r=run(["bash",str(child/"replay.sh"),*argv[1:]],env=dict(environ,RK_M5_INPUT_ROOTS=pathsep.join(map(str,roots))),check=True,stdout=-1)
assert r.stdout==(child/"replay.txt").read_bytes()

from fractions import Fraction as F
direct=bool(argv[1:])
num=0
for u,f,H,Kp,R,M,beta in (
    (F(2), F(7), F(3), F(-5), F(0), F(11), F(4,13)),
    (F(0), F(-4), F(1), F(7), F(3), F(13), F(1,17)),
    (F(-3), F(-6), F(2), F(-5), F(7), F(3), F(5,21))):
    a=u/f
    if not direct:
        q=u*M/(H*Kp)
        qw=-f*M/(H*Kp)
        bw=R*q
        bw2=R*qw
        b=beta-u*u*R*M/(H*f*Kp)
        assert q+a*qw==0
        assert bw+a*bw2==0
        assert b+a*bw==beta
        assert b+2*a*bw+a*a*bw2==beta
    else:
        factor=M/(H*Kp)
        signed=lambda p: factor*(p[0]*u-p[1]*f)
        defect=-factor*f*R
        B=lambda v,w: beta*v[0]*w[0]+defect*(v[1]-a*v[0])*(w[1]-a*w[0])
        z=(F(1),a)
        assert signed(z)==0
        assert B(z,(F(0), F(1)))==0
        assert B(z,(F(1), F(0)))==B(z,z)==beta
    num+=1
print("Independent fixed ordered cross-cardinal prerequisite matched.")
print("Exact signed local lifts checked:",num)
