"""A strict separated family with genuine high transmission and three paid primitive coordinates."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-virtual-six-two-family-entrance'))
from entrance import *
import argparse

def switched():
    old,L,B,_=result()
    # Keep one early family position. Old coefficients on the omitted
    # copy can be redirected to the early copy on every Phi through six.
    A=[list(r)for r in old[:9]]
    for r in old[10:]:
        q=list(r[:9])+r[10:]
        q[8]+=r[9]
        A.append(q)
    assert len(A)==13
    def h(ridx):
        F0=tree(A[:ridx],T6,H); c=sum(A[ridx])
        return [eq(A[ridx],F0[t])-primitive(t,Q(str(c)))for t in T6]
    BB=tree(A[:8],T6,H)
    surf=[eq(B,BB[t])-eq(L,BB[t])for t in T6]
    assert rnk([h(9),h(10),surf])==3
    for k in range(3):
        if rnk([h(i)for i in (9,10,11)])==3:break
        A[11][7]+=H.one; A[11][5]-=H.one
    abc=[h(i)for i in (9,10,11)]
    assert rnk(abc)==3 and all(not h0 for ds in [surf]+abc for t,h0 in zip(T6,ds,strict=True)if size(t)<=5)
    M=[list(a)for a in zip(*abc,strict=True)]
    dt=solve(M,surf,H)
    assert all(eq(a,dt)==v for a,v in zip(M,surf,strict=True))
    assert rankpairs(A[:12],T6)==(12,12)
    G=tree(A,T6,H)
    assert all(eq(A[-1],G[t][:-1])==primitive(t,Q(4,5))for t in T6)
    # Actual null direction on all thirteen earlier donors, with unit tap
    # to w=4/5, physically after all early family and three alias sites.
    z=solve([row[:-1]for row in G.values()],[-row[-1]for row in G.values()],H)+[H.one]
    assert all(not eq(z,row)for row in G.values()) and z[-1]==H.one
    g0=pad([2*a-b for a,b in zip(L,B,strict=True)],len(A))
    A.append([a+b for a,b in zip(g0,z,strict=True)])
    S7=tree(A,T,H)
    assert all(2*eq(A[8],S7[t][:8])-eq(A[-1],S7[t][:-1])==recip(t)for t in T6)
    assert all(eq(z,S7[t][:-1])==0 for t in T6)
    witness=next((t,eq(z,S7[t][:-1]))for t in T if size(t)==7 and eq(z,S7[t][:-1]))
    print('Genuine three ordinary size-six primitive directions; actual virtual family slope coordinates:',*[str(u)for u in dt])
    print('Actual late family null tap to w=',z[-1],', first higher incoming read changed:',witness)
    return A,L,B,z,dt,witness

def emit(q):
    A,L,B,z,dt,wit=q
    f=lambda aa:list(map(str,aa))
    return (json.dumps(dict(A=[f(a)for a in A],L=f(L),B=f(B),d=f(z),family_depth=f(dt),
                            witness=[wit[0],str(wit[1])]),sort_keys=True,separators=(',',':'))+'\n').encode()

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--emit',type=Path)
    u=p.parse_args();b=emit(switched())
    print('Literal SHA-256:',hashlib.sha256(b).hexdigest())
    if u.emit:u.emit.write_bytes(b)
    else:assert Path(__file__).with_name('literal.json').read_bytes()==b
