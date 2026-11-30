"""The independent old contrast minor and the two numerator dimensions."""
from pathlib import Path
import sys
r=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(r/'erk12-off-one-earlier-rational-square'))
from square_certify import QF,shape,size,rows,weights,T5,T6,dot

def old_minor():
    A=[[QF(t)for t in row.split()]for row in rows]
    BB=[QF(t)for t in weights.split()];c=list(map(sum,A))
    assert any(BB[1:])
    profiles=shape(A,T6)
    assert all(dot(BB,v)==QF(1,size(t))for t,v in profiles.items())
    ta=((),((),()));tb=((),(),(),())
    def E(t,j):
        u=[5*dot(a,profiles[t][:i])-c[i]**5 for i,a in enumerate(A)]
        return dot(BB,[v*x**j for v,x in zip(u,c,strict=True)])
    assert size(ta)==size(tb)==5 and ta in T5 and tb in T5
    entries=[[E(ta,j),E(tb,j)]for j in (1,2)]
    assert entries==[[QF(-1,216),QF(-1,432)],[QF(-1,144),QF(-13,2592)]]
    (a,b),(c,d)=entries
    assert a*d-b*c==QF(1,139968)
    print('Independent exact old E1,E2 contrast minor:',a*d-b*c)

def degrees():
    for n,m,rank in [(9,5,13),(10,6,14)]:
        # F P_n intersects h P_m in Fh * P_min(n-7,m-2), since gcd(h,F)=1.
        dim=n+1+m+1-max(0,min(n-7,m-2)+1)
        bound=max(n+2,m+7)
        assert dim==bound+1==rank
    print('Exact scalar numerator counts at V10 and V11: 13, 14.')

if __name__=='__main__':old_minor();degrees()
