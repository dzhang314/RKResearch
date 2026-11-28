"""Exact source-level closure, both algebraic fifth-slope-loss branches."""
from slope_loss_model import branch,g,zero,exact,lift,univ,coeffs,inverse
from functools import reduce
from time import monotonic

def norm(A,M):
    assert A.degrees()[1]==0
    q=univ(lift(M).resultant(A,0),2)
    assert q
    return q/q.leading_coefficient()

def over_field_div(P,Q,M,red):
    """Exact gamma-polynomial division in Q[s]/M (no shared conjugate assumption)."""
    n=Q.degrees()[2]
    ui=inverse(coeffs(Q,2)[n],M)
    T=P
    V=zero
    while T and T.degrees()[2]>=n:
        m=T.degrees()[2]
        a=red(coeffs(T,2)[m]*ui)*g**(m-n)
        V+=a
        T=red(T-a*Q)
        assert not T or T.degrees()[2]<m
    assert not T and red(V*Q)==P
    return V

def rproj(A,B,M,red):
    v=red(A.resultant(B,1))
    assert v
    return v

def check(which):
    M,red,L,H,ps,reg,loss=branch(which)
    d=M.degree()
    de=lambda A:A.degrees()[1:]
    dl,na,nb,F4,F5,F6,_=reg
    assert [de(A) for A in [dl,na,nb,F4,F5,F6]]==[
        (3,7),(3,3),(0,4),(3,7),(3,11),(7,15)]
    rows=[(F4,F5),(F4,F6),(F5,F6)]
    resultants=[rproj(A,B,M,red) for A,B in rows]
    assert [de(a) for a in resultants]==[(0,51),(0,91),(0,119)]
    # Divide exact powers over the original Q(s), not the norm fields.
    # The actual guard is nb=beta*Delta != 0 for the actual s.
    nb3=red(nb**3)
    clean=[]
    for l,e,k in zip(resultants,[9,16,16],[30,63,91]):
        assert min(i for (_,_,i) in l.to_dict())==e
        ll=over_field_div(exact(l,g**e),nb3,M,red)
        assert de(ll)==(0,k)
        clean.append(norm(ll,M))
    assert [p.degree() for p in clean]==[30*d,63*d,91*d]
    assert reduce(lambda a,b:a.gcd(b),clean)==1

    # In rank loss nb=na=0; D(s) and the signed fourth pad give
    # Delta_as != 0, use that actual alternative anchor. No division
    # by the vanished ab determinant (and no assertion about F6 at hole7).
    G=loss[4]
    assert de(G)==(3,11)
    h=rproj(na,G,M,red)
    assert de(h)==(0,39)
    v,w=norm(nb,M),norm(h,M)
    assert [f.degree() for f in (v,w)]==[4*d,39*d]
    assert v.gcd(w)==1

    print(f"branch {which} (degree {d}): regular primitive norms {[p.degree() for p in clean]}, gcd 1;"
          f" early rank-loss norms {[f.degree() for f in (v,w)]}, gcd 1",flush=True)

if __name__=='__main__':
    t=monotonic()
    check(1)
    check(2)
    print(f"all arithmetic-front J=0 actual sixth-hole phases excluded ({monotonic()-t:.2f}s)")
