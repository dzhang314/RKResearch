"""Prescribe the quadratic h cofactor from the three true late columns."""
from narrow import data

def target(K,H,ordinary):
    Z,O=K.Z,K.O
    ck,val=K.check,K.val
    u,dd,M,Rcross,ka,Hu=data(K,H,ordinary)
    x=(O+u)/2
    Ut=list(ordinary[-1:-4:-1])  # y,z,v in actual chronological reverse
    y,z,v=[(O+r)/(2*ck(x))for r in Ut]
    Q=3*v*(y*y+z*z)-14*v*y*z+y*z*(y+z)
    C=(1-y)*Q/ck(3*(3*y-z))
    Ii=-v*v*(v*v-2*v*(y+z)+6*y*z)/12
    hy=-y*y/ck(4*(1-y))
    hz=z*z*(3*y-z)/ck(12*(1-y)*(y/3-z))
    hv=-Ii/ck(C)
    assert K.n(y-3*z)
    xx=x*x*x
    Y=[xx*f*(t-u)*ka(t)for f,t in zip((hy,hz,hv),Ut)]
    R=[Z]
    for i,t in enumerate(Ut):
        p=K.pro([[-w,O]for j,w in enumerate(Ut)if j!=i])
        R=K.add(R,K.scale(p,Y[i]/ck(val(p,t))))
    test=lambda shift:[sum((r*M[i+shift][j]for i,r in enumerate(R)),Z)for j in (0,1)]
    return test(0)+test(1),(u,dd,M,R,ka,Hu,xx*hy,xx*hz,xx*hv,Q)

def ingress(S):
    from flint import arb
    from narrow import q,PolyOps
    a,d,H,_,_=S
    A,B=arb(a).sqrt(),arb(d).sqrt()
    roots=[A,-A,arb(0),B,-B,-arb(q(1,7)),arb(q(1,7)),arb(q(1,3)),-arb(q(1,3))]
    K=PolyOps(arb(0),arb(1),lambda x:x>0 or x<0)
    f,M=target(K,list(map(arb,H)),roots)
    assert all(K.n(v)for v in M[6:10])
    assert K.n(K.val(M[3],M[0]))
    print("Local actual h triple guard and unpooled cofactor normalization live; remaining four genuine chronology equations:",
          [1 if v>0 else -1 if v<0 else 0 for v in f],flush=True)
