"""Exact five-reference moment dual for the movable anchored V7 gate."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-endpoint-corrected-mode'))
from exact_early import *
from itertools import combinations


def dual(P):
    z,o=I(0),I(1);A,_,eta,bb=old(P)
    shape0=shape(A[:7],T5);cc=[sum(r)for r in A[:7]]
    def e1(t):
        p=[c*(5*dot(r,shape0[t][:j])-c**5)for j,(r,c)in enumerate(zip(A[:7],cc,strict=True))]
        return dot(bb,p)
    relevant=[(t,e)for t,e in zip(T5,eta,strict=True)if size(t)==5]
    oldminor=next((e1(t)*b-e1(s)*a,t,s)for (t,a),(s,b)in combinations(relevant,2)if e1(t)*b-e1(s)*a)
    assert oldminor[0]
    h,F=P['h'],P['F'];Z=nod(P['clk'][:-1]);cf=P['refs'];w=[]
    for a in cf:
        v,rr=pdiv(h,[-a,o]);assert all(contains0(r)for r in rr)
        qa=sum(t/(j+1)for j,t in enumerate(v))/ev(deriv(h),a)
        w.append(qa*(1-a)*ev(Z,a)/ev(F,a))
    nu=lambda k:sum(m*(1-a)*a**k for m,a in zip(w,cf,strict=True))
    M=[[nu(i+j)for j in range(3)]for i in range(3)]
    lhs,ps=solve_rect(M,[-nu(i+3)for i in range(3)],3)
    assert all(I.box(a).sign()for a in ps)
    G=list(lhs)+[o]
    L=add(xy(G,2),mul([-o,o],deriv(G)))
    assert all(contains0(sum(m*(1-a)*a**k*ev(G,a)for m,a in zip(w,cf,strict=True)))for k in range(3))
    # T_j=(1-X) * sum_{i<=j} (i+1) X^i / ((j+1)(j+2)).
    def tj(j):return mul([o,-o],[Q(i+1,(j+1)*(j+2))for i in range(j+1)])
    T=[z]*5
    for j,l in enumerate(L):T=add(T,xy(tj(j),l))
    assert all(contains0(a-b)for a,b in zip(T,mul([o,-o],G),strict=True))
    m=[sum(aw*ev(L,q)*q**j for aw,q in zip(w,cf,strict=True))for j in range(4)]
    residues=[m[0]*m[2]-m[1]**2,m[0]*m[3]-m[1]*m[2]]
    assert m[0].sign()and all(r.sign()for r in residues)
    print('Literal E1/eta old grade-five minor',str(oldminor[0]),flush=True)
    print('First-mesh dual m0..m3',[a.show()for a in m],'; both failed Hankel gates',
          [r.show()for r in residues],flush=True)
    return m

if __name__=='__main__':dual(early())
