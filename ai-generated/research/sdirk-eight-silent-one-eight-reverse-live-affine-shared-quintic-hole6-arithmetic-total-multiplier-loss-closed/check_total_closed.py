"""Exact guarded total multiplier loss, no reduction of an unknown tableau."""
from total_model import *
from split_crt import lift_crt
from flint import nmod_poly

def maxdivide(A,B):
    """Find all exact powers of a true source guard in Q(t)[gamma]."""
    b=red(B*cj(B))
    k=0
    while 1:
        q,e=divmod(red(A*cj(B)),b)
        if e:return A,k
        assert red(q*B)==A
        A=q;k+=1

def gamma(U,p):
    a=U.to_dict()
    assert not U.degrees()[0]
    return nmod_poly([int(a.get((0,j,0,0),0)) for j in range(U.degrees()[1]+1)],p)

def check():
    A,B,X,L,nb,extra=total_model()
    G,S,cap=lift_crt(A,L)
    assert cap==826 and G.degrees()==(1,0,744,0,0)
    for z0 in (-1,1):
        z=C.constant(z0)
        R,T=at(A,2,z),at(L,2,z)
        assert [u.degrees()[1] for u in (R,T)]==[14,17]
        assert at(G,2,z)==S*red(R.resultant(T,1))
    print("two independent exact reference samples agree",flush=True)
    p0=min(k for (_,_,k,_,_) in G.to_dict())
    U,e=maxdivide(divide(G,g**p0),nb)
    assert (p0,e)==(74,18) and U.degrees()==(1,0,598,0,0)
    assert red(U*g**p0*nb**e)==G
    p=1009
    assert fmpz(p).is_prime()
    t0=next(z for z in range(p) if (2*z*z-1)%p==0)
    assert 4*t0%p!=0
    V=nmod_mpoly_ctx.get(("r","g","s","y"),p,ordering="lex")
    mod=lambda a:mod2(a,p,t0,V)
    q,l,l0=map(mod,extra)
    assert q.resultant(l,2)==l0
    a,b,x,l=map(mod,(A,B,X,L))
    assert [tuple(w.degrees()[:2]) for w in (a,b,x,l)]==[(14,28),(17,33),(30,59),(17,25)]
    assert S%p and gamma(mod(G),p)==S*gamma(a.resultant(l,0),p)
    u=gamma(mod(U),p)
    assert u.degree()==598
    g1=gamma(a.resultant(b,0),p)
    g2=gamma(a.resultant(x,0),p)
    assert g1.degree()==832 and g2.degree()==1606
    assert u.gcd(g1).degree()==176
    assert u.gcd(g1).gcd(g2)==1
    print("exact diagonal degree 744; true gamma^74 n_beta^18 removed; residual degree 598",
          flush=True)
    print("both exact nominal auxiliary degrees retained; guarded gamma gcd 1 at 1009",flush=True)
    print("all actual-sixth regular arithmetic-front total multiplier loss excluded",flush=True)

if __name__=="__main__":
    check()
