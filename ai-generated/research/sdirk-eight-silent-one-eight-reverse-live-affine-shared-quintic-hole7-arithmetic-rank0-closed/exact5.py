from rank5_model import *
from flint import fmpq_mat
from functools import lru_cache

@lru_cache(None)
def exact_base():
    M,R,lc,rc,red,rows,guards,params=model()
    Vabs=univar(lift(M,1).resultant(R,1),0,4)
    assert Vabs.degree()==24 and Vabs.leading_coefficient()==1 and Vabs[0]
    assert [(f.degree(),i) for f,i in Vabs.factor()[1]]==[(24,1)]
    return M,R,lc,rc,red,rows,guards,params,Vabs


def inverse_base(T,red):
    """Inverse in the exact 24-dimensional coefficient field by a rational solve."""
    basis=[(i,j,0,0) for i in range(3) for j in range(8)]
    assert T and T.degrees()[2:]==(0,0)
    cols=[red(T*C.from_dict({e:1})).to_dict() for e in basis]
    A=fmpq_mat([[s.get(e,0) for s in cols] for e in basis])
    b=fmpq_mat([[int(i==0)] for i in range(len(basis))])
    w=A.solve(b); V=C.from_dict({e:w[i,0] for i,e in enumerate(basis) if w[i,0]})
    assert red(T*V)==1
    return V


def divided(P,Q,idx,red):
    d=Q.degrees()[idx]
    l=coeff(Q,idx,d)
    assert l and l.degrees()[2:]==(0,0)
    i=inverse_base(l,red) if l!=1 else one
    X=C.gens()[idx]; O=zero; F=P
    while F and F.degrees()[idx]>=d:
        e=F.degrees()[idx]
        k=red(coeff(F,idx,e)*i)*X**(e-d)
        O+=k
        F=red(F-k*Q)
        assert not F or F.degrees()[idx]<e
    assert red(O*Q)+F==P
    return O,F


def quotient(P,Q,idx,red):
    V,err=divided(P,Q,idx,red)
    assert not err
    return V


def monic(P,idx,red):
    i=inverse_base(coeff(P,idx,P.degrees()[idx]),red)
    A=red(i*P)
    assert coeff(A,idx,P.degrees()[idx])==1
    return A


def gcd(P,Q,idx,red):
    while Q:
        P,Q=Q,divided(P,Q,idx,red)[1]
    return monic(P,idx,red)

@lru_cache(None)
def exact_s():
    M,R,lc,rc,red,rows,guards,params,Vabs=exact_base()
    A,T,G=rows
    U=guards[2]
    S=project(red,rows)
    W=quotient(S,U,2,red)
    a2,t2=[coeff(P,3,2) for P in (A,T)]
    H=gcd(a2,t2,2,red)
    print('exact degree S / U',W.degrees()[2],'leading A,T,common',a2.degrees()[2],t2.degrees()[2],H.degrees()[2],flush=True)
    assert H.degrees()[2:]==(1,0)
    Z=quotient(W,H,2,red)
    assert Z.degrees()[2:]==(3,0)
    assert red(U*H*Z)==S
    Ar,Tr=[divided(P,H,2,red)[1] for P in (A,T)]
    assert [P.degrees()[2:] for P in (Ar,Tr)]==[(0,1),(0,1)]
    assert red(Ar.resultant(Tr,3))
    print('exact s projection 6 = genuine anchor U2 times degree-loss locator H1 times regular Z3; specialized y degrees 1/1',flush=True)
    return Z,H,(Ar,Tr),S

if __name__=='__main__':exact_s()
