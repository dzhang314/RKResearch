#!/usr/bin/env python3
"""Exclude the singular actual pair-to-terminal mass map by the shared direct rows."""
assert __debug__
from pathlib import Path
from runpy import run_path

shared=run_path(str(Path(__file__).resolve().with_name("sdirk16-affine-linked-fresh-direct-guards.py")))
globals().update((k,shared[k])for k in ("Ball","qdata","itp","sep","root","direct",
                                        "prefix_syl","eval_center","margin"))

def check_nonzero_moment_minor():
    def H(a):
        m0,m1,m2,_=qdata(a,0)[1]
        return m0*m2-m1*m1
    P=itp(4,H)
    sep(P[-1])
    old=root(P)
    assert len(old)==4
    expected=((10,12,10),(8,14,12),(10,8,14),(10,12,12))
    floors=[];count=0
    for a,e_counts in zip(old,expected):
        rows=[]
        for t in range(3):
            i,d=[j for j in range(3)if j!=t]
            def at(T,column,third):
                E,X,I=direct(a,T,t,third)
                return prefix_syl(E,(X,I)[column])
            X=itp(16,lambda T:at(T,0,i))
            sep(X[-1])
            terms=root(X)
            rows.append(len(terms))
            for j in (i,d):
                I=itp(16,lambda T:at(T,1,j))
                m=min(margin(eval_center(I,T))for T in terms)
                assert m>Ball.unit//(1<<64)
                floors.append(m.bit_length()-1-Ball.bits)
                count+=len(terms)
        assert tuple(rows)==e_counts
    assert count==264
    print("Four moment-minor old boxes, terminal counts",expected,
          "true-third cuts/margin floor",(count,min(floors)),flush=True)

if __name__=="__main__":
    check_nonzero_moment_minor()
