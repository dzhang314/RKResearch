#!/usr/bin/env python3
"""Role-only fixed measured-unit/numerical-zero refunds and true reflected retap."""
from ast import FunctionDef, get_source_segment, parse
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path
from sys import argv
from textwrap import indent

assert __debug__ and len(argv)==2
base=Path(argv[1])
def pinned(name,digest):
    path=base/name
    b=path.read_bytes()
    assert sha256(b).hexdigest()==digest,name
    return path,b.decode()
external,_=pinned("dirk14-external-clock-replay.py",
    "96a5b69898425c135b2d9c89cff5ae32b8a31eb47c92bf5c29872006259e509d")
_,repeat=pinned("dirk14-six-proper-current-repeat-replay.py",
    "10efb6b95b9af45c7a08ac6b620189f644edcb0e98e729c1c1336b2a106ee567")
_,direct=pinned("dirk14-single-support-fourth-refund-replay.py",
    "1673fc97470c2de3cbd7ddffa54d8a1cc3f35b887a06d3352fc7532730818c7e")
_,leading=pinned("dirk14-twelve-dead-leading-triple-replay.py",
    "468c235962b4c24219032db80962e5e8e6e89bf44dc0962401d3d1c810c26b68")
def fn(source,name):
    obj,=(n for n in parse(source).body if isinstance(n,FunctionDef) and n.name==name)
    return get_source_segment(source,obj)
def sub(source,old,new):
    assert source.count(old)==1,old
    return source.replace(old,new)

p=100931
proper=[19534,20887,49996,50936,80045,81398]
U=[1,*proper]
ext=run_path(str(external))
field=ext["helpers"](p,proper)
inv,hull,ev,card,J,det,*_=field
override={**ext,"helpers":lambda q,unused: ext["helpers"](q,proper)}
E={"prod":prod,"_dirk14_external_shared":lambda:override}
four=fn(repeat,"_dirk14_four_passive_reads")
four=sub(four,"for tau in (x for x in proper if x not in R):",
              "for tau in (x for x in [0,*proper] if x not in R):")
exec(four,E)
two_fourths=E["_dirk14_four_passive_reads"](p,U)
assert two_fourths==[(140,[10228,15196,71911,58235]),
                     (560,[5715,77630,79137,37324,6088])]

exec(fn(repeat,"_one_active_simplex_rank"),E)
first=fn(repeat,"_one_active_fifth_refunds")
first=sub(first,"        if p != 100279:\n            continue\n","")
exec(first,E)
first=E["_one_active_fifth_refunds"](p,U,field,ext["binary_ops"](p),ext["binary_resultant"])
assert first==[(35,[46719,49319,59017]),(210,[82126,48418,41924]),
               (1680,[76945,53501,36474])]

start,end="def weight(T,x):","assert (counts,products,guards)"
assert direct.count(start)==direct.count(end)==1
body=direct[direct.index(start):direct.index(end)]
body=sub(body,"                    for sigma in pair:",
              "                    for sigma in (pair if t==last else ()):")
F=dict(inv=inv,hull=hull,card=card,J=J,prod=prod,combinations=combinations,p=p,S=U)
exec(body,F)
second=F["counts"],F["products"],F["guards"]
assert second==([1260,10080,5040],[97921,24291,99499],[57641,96625,60473,100513])

counts,units=[0,0],[1,1]
for R in combinations(U,4):
    KR=hull([0,*R])
    ex=[x for x in [0,*U] if x not in R]
    for last in R:
        T=[x for x in R if x!=last]
        KT=hull([0,*T])
        a={x:J(KT,x)*F["weight"](T,x)*inv(J(KR,x))%p for x in T}
        for j,roles in enumerate((combinations(ex,2),((x,) for x in ex))):
            for roots in roles:
                z=sum(a[x]*prod(x-t for t in roots) for x in T)%p
                assert z,(R,T,roots)
                counts[j]+=1
                units[j]=units[j]*z%p
assert (counts,units)==([840,560],[79214,68316])
print("pinned proper/unit measured, zero allowed:",p,two_fourths,first,*second,counts,units)

bootstrap=leading.split("assert len(set(proper)|{0,1})==8",1)[0]
bootstrap=sub(bootstrap,"p=100279",f"p={p}")
bootstrap=sub(bootstrap,"proper=[26138,39768,49844,50436,60512,74142]",f"proper={proper}")
M={}
exec(bootstrap,M)
axis=fn(leading,"reverse_four_axis_seed_guards")
wm,xm,em="        # Seed zero at w:","        # Seed zero at x:","    assert counts==[3360,3360]"
assert all(axis.count(k)==1 for k in (wm,xm,em))
head,third=axis.split(wm)
third,fourth=third.split(xm)
fourth,_=fourth.split(em)
head=sub(head,"    for u,v,w,x in permutations(labels,4):",
    "    for u,v,w,x in permutations([0,*labels],4):\n"
    "        if not u or not v or (w!=0 and x!=0):\n            continue")
old="""        C2,C3,Cx=card(slots2),card(slots3),card(slotsx)
        J2=[at(J(f),v) for f in C2]
        J3=[at(J(f),w) for f in C3]
        Jx=[at(J(f),x) for f in Cx]"""
new="""        C2=card(slots2)
        J2=[at(J(f),v) for f in C2]
        if w:
            C3=card(slots3)
            J3=[at(J(f),w) for f in C3]
        if x:
            Cx=card(slotsx)
            Jx=[at(J(f),x) for f in Cx]"""
head=sub(head,old,new)
exec(head+"        if w==0:\n"+indent(wm+third,"    ")+
          "        if x==0:\n"+indent(xm+fourth,"    ")+
          "    return counts, products\n",M)
retap=M["reverse_four_axis_seed_guards"]()
assert retap==([840,840],[58182,29873])
print("pinned reflected numerical-zero raw axis:",p,*retap)
