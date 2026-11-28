"""All exact diagonal polynomials and only actual-unit deflations."""
from pure5_model import *
from time import monotonic
from itertools import product

@lru_cache(None)
def project(front,rear,slot):
    F,G,Q4,guards,vals=model(front,rear,slot)
    g,la,lb,qx,q1,com,xz,xa,xb,Tx=guards
    raw=red(F.resultant(G,2))
    assert raw.degrees()[1]==(116 if rear=='star' else 152)
    ex=0
    if front=='arithmetic' and slot==3:
        ex=2 if rear=='star' else 1
    C20=divide(com,red(la*lb))
    assert C20 and C20.degrees()[1]==20 and red(C20*la*lb)==com
    D4=divide(Tx,1-2*g)
    assert D4 and D4.degrees()[1]==4 and red(D4*(1-2*g))==Tx
    L=red(g**(16 if rear=='star' else 17)*la*lb*qx**3)
    L=red(L*red(xz**ex)*C20)
    if rear=='arithmetic':L=red(L*D4)
    V=divide(raw,L)
    assert V and red(V*L)==raw
    assert V.degrees()[1]==(52 if rear=='star' else 83)-ex
    print(front,rear,slot,'exact degrees F/G',F.degrees()[1:],G.degrees()[1:],
          'resultant',raw.degrees()[1],'retained',V.degrees()[1],flush=True)
    return V

if __name__=='__main__':
    st=monotonic()
    for spec in product(('star','arithmetic'),('star','arithmetic'),(2,3)):
        project(*spec)
    print('elapsed',monotonic()-st)
