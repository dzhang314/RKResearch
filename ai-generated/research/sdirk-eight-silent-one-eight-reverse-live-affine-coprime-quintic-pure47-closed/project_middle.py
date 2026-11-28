"""Exact outer diagonal project, taking out only actual stated units."""
from middle_model import *

@lru_cache(None)
def project(front,rear):
    F,N,Q4,G,vals,guards=middle(front,rear)
    gamma,la,lb,qx,q1,com,z0,xa,xb,xx=guards
    C20=divide(com,red(la*lb)); D4=divide(xx,1-2*g)
    assert C20 and D4 and [C20.degrees()[1],D4.degrees()[1]]==[20,4]
    R=red(F.resultant(N,2))
    assert R.degrees()[1]==(224 if rear=='star' else 290)
    P=red(g**32*red(la**2*lb**2*C20**2))
    if rear=='arithmetic':P=red(P*D4**2)
    Z=divide(R,P)
    assert Z and red(Z*P)==R
    assert Z.degrees()[1]==(132 if rear=='star' else 190)
    print(front,rear,'exact raw gamma degree',R.degrees()[1],
          'actual guard degree',P.degrees()[1],'retained',Z.degrees()[1],flush=True)
    return Z
