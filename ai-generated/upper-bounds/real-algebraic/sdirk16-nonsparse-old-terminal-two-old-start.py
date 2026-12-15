
#!/usr/bin/env python3
"""Old terminal after two old live rows, in the no-paid-kernel chart."""
from pathlib import Path
from runpy import run_path
assert __debug__
ap=run_path(str(Path(__file__).resolve().parent/"sdirk16-nonsparse-affine-old-pair.py"))
p=ap["p"]
Ball,one,zero,cover,RT,peval,margin,K0,C0,sep=(p[k]for k in
    ("Ball","one","zero","cover","RT","peval","margin","K","C","sep"))
old_data=ap["old_data"]
out=[[],[],[]]
def check(old,K,co,yi,kind):
    y=old[yi]
    for zi,z in enumerate(old):
        if zi==yi:continue
        T=old[3-zi-yi]
        R=RT(T)
        Fy=peval(R,y)/sep(peval(K,y))
        Fz=peval(R,z)/sep(peval(K,z))
        rr=Fz-(1+(z-y-2)*co(z))*Fy
        out[kind].append(rr)
for a in cover([Ball.fromval(j)for j in (-6,18,-9,1)],114):
    kk=sep(peval(K0,a))
    check([one,a,4*one-a],K0,lambda x:C0(x,kk),1,0)
for yi,poly in enumerate(((1,-7,4),(-6,45,-90,60,-14,1),(-9,23,-14,2))):
    for a in cover([Ball.fromval(j)for j in poly],114):
        K,C=old_data(a)
        check([one,a,2*a-1],K,lambda x:peval(C,x),yi,1)
for aa,yi in ((2,1),(3,0)):
    a=Ball.fromval(aa)
    K,C=old_data(a)
    check([one,a,2*a-1],K,lambda x:peval(C,x),yi,2)
assert list(map(len,out))==[6,20,4]
assert all(min(map(margin,v))>b*Ball.unit for v,b in zip(out,(16,256,32)))
# For g_b=0, rule out every old first row, regardless of the terminal.
hull=p["hull"]
J=p["prior"]["JN"]
aa=cover([Ball.fromval(j)for j in (-17,39,-24,4)],110)
assert len(aa)==3
for a in aa:
    old=[one,a,2*a-1]
    K,C=old_data(a)
    for x in old:sep(peval(C,x))
    assert margin(peval(J(hull(old)),old[2]))>Ball.unit//32
print("Old terminal after two old live rows: 6+20+4 cuts, three zero-third ingress guards.")
