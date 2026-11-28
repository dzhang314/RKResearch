from model import *
from time import monotonic

@lru_cache(None)
def project(front,slot):
    R,T,B,gs=model(front,slot)
    a1,b1,beta,g0,f0,x0,c0,Sr=gs
    S,LG,K,J,D=B
    x=T[6]
    Sx=at(S,4,x)
    X=quo(Sx,r-x,3)
    assert X.degrees()[3:]==(1,0)
    print(front,slot,'potential exact r guards A B Sr Sx/(r−x) degrees',
          [P.degrees()[3] for P in (a1,b1,Sr,X)],flush=True)
    C3=quo(Sr,red(g0*f0*x0*c0),3)
    assert C3.degrees()[3:]==(3,0)
    trace=red(x0*c0*C3)
    assert red(trace*g0*f0)==Sr
    Z=R
    ex=[]
    for P in (a1,b1,trace,X):
        n=0
        while True:
            v,w=rem(Z,P,3)
            if w:break
            Z=v;n+=1
            assert Z
        ex.append(n)
    print(front,slot,'guard removal exponents',ex,'residue r degree',Z.degrees()[3],flush=True)
    ZZ=Z
    for P,n in zip((a1,b1,trace,X),ex):
        for i in range(n):ZZ=red(ZZ*P)
    assert ZZ==R and ex==[3,1,1,3] and Z.degrees()[3]==10
    return Z,X

if __name__=='__main__':
    st=monotonic()
    for md in product(('star','arithmetic'),(2,3)):
        project(*md)
    print('elapsed',monotonic()-st)
