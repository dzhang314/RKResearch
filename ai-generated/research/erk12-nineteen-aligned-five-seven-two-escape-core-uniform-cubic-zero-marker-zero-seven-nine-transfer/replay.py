#!/usr/bin/env python3
"""Add the repeated-nonzero-V recipient checks without changing the original replay."""
from hashlib import sha256
from pathlib import Path

historic=(Path(__file__).resolve().parent.parent
          / "erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-clean-seven-nine-exit" / "replay.py")
source=historic.read_bytes()
assert sha256(source).hexdigest()=="b5fbc535301fe91015f4e5ff607e78bb268436ea6091a0d54cd3968a335c8cbe"
replay=source.decode("utf-8")
anchor="   zy=last.roots();assert len(zy)==2"
extra="""   for y in xs:
    lv=[ell(y)for ell,_ in cuts]
    e8=base(rr,vr);e9=base(Fq(x),Fq(0))
    v8=[rr**5,rr*rr*vr,w8];v9=[Fq(x)**5,Fq(0),W9]
    U8=[ff-dot(fc,e8)-(w8-dot(wc,e8))*l for ff,fc,l in zip(v8,fs,lv)]
    U9=[ff-dot(fc,e9)-(W9-dot(wc,e9))*l for ff,fc,l in zip(v9,fs,lv)]
    assert any(value != 0 for value in cross(U8,U9))
    stats["repeat_raw10"]+=1
"""
counts="assert dict(stats)=={'repeat9':60,'new9':60,'r8':180,'repeat10':720,'new10':360,'raw':360}"
line='print("all 360 raw-ten quadratic candidates fail the original three-fold grade-six determinant")'
for old,new in [(anchor,extra+anchor),
                (counts,counts[:-1]+",'repeat_raw10':720}"),
                (line,'print("all 720 repeated raw-ten clocks give padded duplicates; 360 fresh raw candidates fail the grade-six determinant")')]:
    assert replay.count(old)==1
    replay=replay.replace(old,new)
exec(compile(replay,str(historic),"exec"),
     {"__name__":"__main__","__file__":str(historic)})
