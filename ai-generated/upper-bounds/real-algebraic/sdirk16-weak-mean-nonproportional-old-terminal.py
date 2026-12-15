#!/usr/bin/env python3
"""Exclude nonmissing old terminal T=1 or C in the generic c=b chart."""
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent
p=run_path(str(base/"sdirk16-weak-mean-nonproportional-fixed-missing.py"))
one,zero,head,root2,cover,RT,compile_F,P5,An,interp,res,roots,sep,det,me,ee,mucheck,hull,peval=[
    p[k] for k in ("one","zero","head","root2","cover","RT","compile_F","P5",
                   "An","interp","res","roots","sep","det","me","ee","mucheck",
                   "hull","peval")]

checked=0
counts=[]
for C in (2-root2,2+root2):
    for T in (one,C):
        terminal=RT(T)
        cs=cover(terminal,210)
        assert len(cs)==4
        pair_count=0
        for c in cs:
            for f in (c,c-C,c-one,c-3*C):
                sep(f)
            H=[zero]*4
            H[-1]=terminal[-1]
            for j in (2,1,0):
                H[j]=terminal[j+1]+c*H[j+1]
            sep(H[3])
            Pc=compile_F(P5,c,[zero]*5)
            Fc=compile_F(An,c,H+[zero])
            pn=lambda y:[peval(f,y) for f in Pc]
            fn=lambda y:[peval(f,y) for f in Fc]
            nodes=[one*j/2 for j in range(-6,8) if j!=0]
            yp=interp(lambda y:res(pn(y),fn(y))/(y**4*(y-c)**8),nodes)
            for y in cover(yp,76):
                for z in roots(fn(y)):
                    if not peval(pn(y),z).contains0():
                        continue
                    for f in (y,y-c,z-y,z-c):
                        sep(f)
                    rows=[me(y),me(c),ee(y),ee(c)]
                    n=[det(rows[:j]+[me(z)]+rows[j+1:]) for j in range(4)]
                    ky=mucheck(y,hull([c,C]))/sep(c*c*(3*C-c)/6)
                    e=sep(n[0]*ky*(z-y)+n[1]*(z-c))
                    f=sep(n[3]+ky*n[2])
                    pair_count+=1
        print("Other old/terminal:",head["enclose"](C,9),head["enclose"](T,9),
              "early source exclusions:",pair_count)
        checked+=pair_count
        counts.append(pair_count)

assert checked==126 and counts==[32,32,32,30]
print("Generic c=b with old nonmissing terminal: all 126 early fibers excluded.")
