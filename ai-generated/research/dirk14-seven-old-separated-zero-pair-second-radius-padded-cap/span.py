"""Original profile coefficient spans independent of all moving proper clock sites."""
from fractions import Fraction
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path

p=Path(__file__).resolve().parent.parent/'dirk14-seven-old-two-proper-repeats-p4/replay.py'
sp=spec_from_file_location("unchanged_literal_old",p)
o=module_from_spec(sp)
sp.loader.exec_module(o)

def check():
    K,Z,O,X=o.K,o.Z,o.O,o.X
    co,h,A,D=o.named()
    B=X*(X-1)
    ch=(o.q(1,5),o.q(2,5))
    sig=[B*(X**j-o.q(6,(j+2)*(j+3)))for j in range(1,4)]
    vc=lambda s:[s.get((j,),Z)for j in range(8)]
    sp=list(map(vc,sig))
    assert o.rank(sp)==3
    trees,size=o.trees(8)
    p={():Fraction(1)}
    v={():[O]*7}
    hv={():[O]*2}
    zd={};zdsh={}
    for i in range(1,9):
        for t in trees[i]:
            if t:
                u=[O]*7
                a=[O]*2
                r=Fraction(1)
                for w in t:
                    f=D(v[w])
                    u=[s*o.dot(row,v[w])for s,row in zip(u,A)]
                    a=[s*o.J(f,x)for s,x in zip(a,ch)]
                    r*=p[w]/size[w]
                v[t]=u;hv[t]=a;p[t]=r
            f=X**(i-1)*K.convert(p[t])
            pol=f-D(v[t])
            if i<=6:
                assert o.rank([*sp,vc(pol)])==3
                if i<=5:assert not pol
            if i<=7 or all(size[w]<=6 for w in t):
                d,e=divmod(pol,B)
                assert not e and d.degree()<=i-3
                q=[h-o.val(f,x)for h,x in zip(hv[t],ch)]
                if i<=7:
                    zd[t]=[d.get((j,),Z)for j in range(5)]+q
                if all(size[w]<=6 for w in t):
                    zdsh[t]=[d.get((j,),Z)for j in range(6)]+q
    assert len(zd)==85 and len(zdsh)==152
    assert o.rank(list(zd.values()))==7 and o.rank(list(zdsh.values()))==8
    print("Original shape-independent coefficient ranks: Z7 7 via 85, shallow Z8 8 via 152.",flush=True)
