"""The regular three-row reconstruction and exact two-parameter obstruction."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-final-q-complete"))
from equations import *
from both_raws import d4, at, places, resU
def swap(f):return ctx.from_dict({(j,i,k):v for (i,j,k),v in f.terms()})
def resT(f,g):return swap(resU(swap(f),swap(g)))
def run(pi,order):
    rows=model(pi,order)
    names=['6C','6H','7H','2C','2H','3_','k_']
    @lru_cache(maxsize=None)
    def mi(s):return d4([rows[names[int(n)]] for n in s])
    if order in ['CRI','CIR','RCI']:
        if order.startswith('C'):
            assert not any(rows['6C'][:-1]);q=sat(rows['6C'][-1].n)
        else:q=mi('0126')
        assert q.degrees()[:2]==(0,3)
        first,last={'CRI':['1234','2346'],'CIR':['1234','1236'],'RCI':['0123','0124']}[order]
        f,g=mi(first),mi(last)
        def check(w,p):
            a,b,h=[at(x,w,p) for x in [f,g,q]]
            return a.degrees()[0]==f.degrees()[0] and b.degrees()[0]==g.degrees()[0] and h.degrees()[1]==3 and h.gcd(a.resultant(b,'T')).total_degree()==0
        typ='cubic';degrees=(f.degrees()[0],g.degrees()[0])
    elif order=='ICR':
        f,g,h=map(mi,['0345','0234','0124'])
        p1=sat(resT(f,g));p2=sat(resT(f,h))
        assert p1 and p2 and not p1.degrees()[0] and not p2.degrees()[0]
        def check(w,p):
            a,b=[at(x,w,p) for x in [p1,p2]]
            return a.degrees()[1]==p1.degrees()[1] and b.degrees()[1]==p2.degrees()[1] and a.gcd(b).total_degree()==0
        typ='U-projections';degrees=(p1.degrees()[1],p2.degrees()[1])
    else:
        # Bound each scalar by an honest univariate equation; the nested
        # resultants compare measurements at finite values, not at infinity.
        assert order in ['RIC','IRC']
        a,b=(['0123','0136'] if order=='RIC' else ['0234','0345']);f=mi(a);g=mi(b)
        p1=sat(resU(f,g));p2=sat(resT(f,g))
        assert p1 and p2 and not p1.degrees()[1] and not p2.degrees()[0]
        fs=[mi('0123')]+([mi('0124')] if order=='RIC' else [])
        def check(w,p):
            a,b=[at(x,w,p) for x in [p1,p2]];rr=[at(x,w,p) for x in fs]
            if a.degrees()[0]!=p1.degrees()[0] or b.degrees()[1]!=p2.degrees()[1] or any(qq.degrees()[0]!=f.degrees()[0] for qq,f in zip(rr,fs)):return False
            for qq in rr:b=b.gcd(a.resultant(qq,'T'))
            return b.total_degree()==0
        typ='finite-box';degrees=(p1.degrees()[0],p2.degrees()[1])
    for w,p in places():
        try:ok=check(w,p)
        except ValueError:continue
        if ok:break
    else:raise AssertionError((pi,order,'no place',degrees))
    print('PASS',''.join(map(str,pi)),order,typ,*degrees,'at',w,'mod',p,flush=True)
if __name__=='__main__':
    for p in orbits()[int(sys.argv[1]) if len(sys.argv)>1 else 0:int(sys.argv[2]) if len(sys.argv)>2 else 15]:
        for o in (sys.argv[3:] or ['CRI','CIR','RCI','ICR','RIC','IRC']):run(p,o)
