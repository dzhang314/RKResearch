#!/usr/bin/env python3
"""Complementary old terminal after a non-old first and a C=0 old second."""
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent
u=run_path(str(base/"sdirk16-nonsparse-old-terminal-zero-mask.py"))
p=u["p"]
Ball,one,zero,sep,margin,cover,RT,C=(u[k]for k in
    ("Ball","one","zero","sep","margin","cover","RT","C"))
bracket,mask_for_frame=(p[k] for k in ("bracket","mask_for_frame"))

def verify():
    aa=cover([Ball.fromval(j)for j in (-6,18,-9,1)],120)
    assert len(aa)==3
    masked=[]
    uu=[[],[]]
    for a in aa:
        s=sep((a*(4-a)-2)/2)
        old=[one,a,4*one-a]
        for i in (0,2):
            T,d=old[i],old[2-i]
            _,B=bracket([a],[[v]for v in RT(T)],[zero,one])
            y=-(B[1]+a*B[2])/sep(B[2])
            sep(C(y,s))
            u["sep_clocks"](old+[y])
            masked.append(mask_for_frame(a,T,d,y))
            vf,vo=u["unmasked_for_frame"](a,T,d,i,y)
            uu[0].extend(vf)
            uu[1].extend(vo)
    assert len(masked)==6
    assert min(margin(x)for x,y in masked)>4096*Ball.unit
    assert min(margin(y)for x,y in masked)>(1<<49)*Ball.unit
    assert list(map(len,uu))==[12,12]
    assert min(map(margin,uu[0]))>64*Ball.unit
    assert min(map(margin,uu[1]))>32*Ball.unit
    print("Complementary old second with C=0: six frames, 12 masked endpoint "
          "and 24 unmasked third-row cuts.")
if __name__=="__main__":verify()
