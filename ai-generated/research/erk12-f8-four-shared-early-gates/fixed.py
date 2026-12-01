"""Actual earliest scalar order-12 compatibility, independent of the forward horizon."""
import os,sys
from pathlib import Path
from hashlib import sha256
source=Path(os.getenv('RK_SEVEN_OLD_PACKET',
    str(Path(__file__).resolve().parent.parent/'erk12-f8-four-shared-latent-ten')))
assert sha256((source/'ingress.py').read_bytes()).hexdigest()=='1b17300b647316da6ea9c4f7ab630c978ff4a3b79588af58287dfac3f74cd360'
sys.path.insert(0,str(source))
from ingress import *
def check():
    L,D,U,V,mu,mp,mt,kr,zp,zt,w,y,ids=ingress()
    assert kr!=AZ
    B=[AO/(wi*yi*(yi-1)*E(nod(v for j,v in enumerate(y)if i!=j),yi))
       for i,(wi,yi)in enumerate(zip(w,y))]
    anchored=y[:3]
    def T(q,s):
        i=y.index(s)
        Q=AZ
        for j in range(3):
            card=nod(v for h,v in enumerate(anchored)if h!=j)
            Q+=(-E(J(q),y[j])/B[j])*E(card,s)/E(card,y[j])
        return B[i]*Q
    ps=list(V.values())
    assert arank([[E(J(q),j)for j in anchored]for q in ps])==3
    print('genuine first-three primitive rank is three; no rank loss on this exact scalar-old fibre',flush=True)
    za=[r+[qdot(mu,U[k][0])]for k,r in V.items()]
    assert arank(za)==4
    for j in range(3,len(y)):
        ff=[k for k,q in V.items()if E(J(q),y[j])+T(q,y[j])!=AZ]
        assert ff
        print('first unshared scalar index',j,'fails actual order-12 grade-four compatibility on',len(ff),
              'original words, first',''.join(ff[0]),flush=True)
    print('all five next-live choices excluded for the fixed scalar-old fibre at every guarded forward horizon',flush=True)
if __name__=='__main__':check()
