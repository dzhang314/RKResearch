"""Small exact division over Q(t), with 2t^2=1."""
from regular_model import C,red

def cj(A):
    return C.from_dict({e:(-v if e[0]&1 else v) for e,v in A.to_dict().items()})

def divide(A,B):
    """Exact division in Q(t)[r,g,s,y] by using a rational conjugate norm."""
    N=red(B*cj(B))
    assert N and N.degrees()[0]==0
    U,E=divmod(red(A*cj(B)),N)
    assert not E and red(U*B)==A
    return U


def mod2(P,p,t0,ctx):
    A={}
    for (i,*e),v in P.to_dict().items():
        e=tuple(e)
        A[e]=(A.get(e,0)+pow(t0,int(i),p)*(int(v.p)*pow(int(v.q),-1,p)%p))%p
    return ctx.from_dict(A)
