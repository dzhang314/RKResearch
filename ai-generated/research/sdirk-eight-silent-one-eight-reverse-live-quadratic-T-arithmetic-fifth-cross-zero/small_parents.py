"""Small signed fifth ratio parents at arithmetic J=0; only true nonzero deflations."""
from fifth_rows import *
@lru_cache(None)
def parents():
    J,M,geo=arithmetic_extra()
    A,B,y,a,b,q,qq,c,x,hs=geo
    guards=((g,2),(s-A,4),(s-B,4),(x-a,2),(x-b,2),(c-a,2),(c-b,2),
            (x-q,4),(c-q,4),(y-A,4),(y-B,4),(y-s,4),(hs,4))
    D=[]
    for ids in ((0,1,2),(0,1,4),(0,1,5)):
        F=mat_minor(*[M[i] for i in ids])
        P=F;ex=[]
        for unit,j in guards:
            k=0
            while (U:=try_divisor(P,unit,j)) is not None:
                assert red(U*unit)==P
                P=U;k+=1
            ex.append(k)
        print('raw',ids,F.degrees()[2:],'true deflations',ex,'remaining',P.degrees()[2:],flush=True)
        D.append(P)
    def cap(A,B):
        i,j=A.degrees()[3],B.degrees()[3]
        w=lambda F,k:max(a-k*b for _,_,a,b,_ in F.to_dict())
        return min((j*w(A,k)+i*w(B,k)+i*j*k,k,w(A,k),w(B,k)) for k in range(-10,11))
    assert cap(D[0],D[1])==cap(D[0],D[2])==(85,-2,20,19)
    print('exact gamma degree caps',cap(D[0],D[1]),cap(D[0],D[2]),flush=True)
    return J,M,tuple(D),geo
if __name__=='__main__':parents()
