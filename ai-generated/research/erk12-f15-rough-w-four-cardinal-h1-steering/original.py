"""Original bush-seven double-unary and its size-eleven elementary comparison."""
import sys
from dep import chain_read, bd
import sensitive
G=sensitive.G
sys.path.insert(0,str(G))
import original as P
sys.path.pop(0)
# This file is called as __main__ by the replay.
from quad import tableau,graft,multi,phi_stage,phi_vec,O,Z
from rooted import density,key
from no_h1_tap import formulas
from pairquad import pairq,elim

def replay(name,calc,A,b,U,t):
    p=calc(A);B=((),)*6
    u=((B,),)
    val=p(u)
    original_gap=val[17]-val[14]
    h,hn,ed=formulas(t,O,True)
    d=U["detpair"]
    tableau.zr(original_gap-d*h)
    def eps(t):return tableau.dot(b,p(t))-O/density(t)
    orig=eps((u,))-eps(tuple(sorted((u,()))))
    u1=tuple(sorted(u+((),)))
    u2=tuple(sorted(u+((),())))
    orig-=(eps(u)-2*eps(u1)+eps(u2))/2
    ww=U["raw"][2]
    tableau.zr(orig+U["lam"][2]*(O-ww)**2*original_gap/2)
    assert 0 not in original_gap and 0 not in orig
    print(name,"actual safe bush7 double-unary w gap",original_gap.str(20),
          "; independent size11 marked weight",orig.str(20))

if __name__=="__main__":
    P.read=chain_read
    A,b,D,Q,N,U,V=P.build()
    t,_=chain_read()
    h,unused,ed=formulas(t,O,True)
    (ap,aq,ar),(bp,bq,br)=pairq(t[:-1],O,h)
    x=t[-1]
    tableau.zr((ap*x+aq)*x+ar)
    tableau.zr((bp*x+bq)*x+br)
    y,F,g=elim(t[:-1],O,h)
    assert 0 not in g
    tableau.zr(y-x)
    tableau.zr(F)
    print("both original feed quadratics agree at the earned fibre's nonzero target H1",
          g.str(20))
    replay("graft + scalar",phi_stage,A,b,U,t)
    replay("multisets + vectors",phi_vec,A,b,U,t)
