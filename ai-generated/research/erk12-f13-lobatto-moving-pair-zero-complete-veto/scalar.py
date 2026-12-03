"""Outward signed Jacobi placement screen from literal strict F11 + F13 columns."""
from itertools import permutations
from flint import arb,fmpq,ctx
import sympy as S
ctx.prec=720
Z,O=arb(0),arb(1)
x=S.symbols("X")
J=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
def fq(a):return fmpq(int(S.numer(a)),int(S.denom(a)))
def intervals(J):
    z=S.Poly(J,x).intervals(eps=S.Rational(1,10**138))
    assert len(z)==5 and all(0<a<=b<1 and m==1 for (a,b),m in z)
    z=[[fq(a),fq(b)]for (a,b),m in z]
    return [arb((a+b)/2,(b-a)/2)for a,b in z]
R=intervals(J)
def I(p,u):return sum((c*u**(j+1)/(j+1)for j,c in enumerate(p)),Z)
def mul(a,b):
    c=[Z]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):c[i+j]+=v*w
    return c
def nodal(cs):
    P=[O]
    for s in cs:P=mul(P,[-s,O])
    return P
def det(v,w):return v[0]*w[1]-v[1]*w[0]
def nz(v):
    assert 0 not in v,v
    return v
def moving(h,e,u,v,a):
    K=nodal([Z,h,u,v])
    M=[I([Z]*k+K,e)for k in range(3)]
    P0=-M[2]/nz(M[0]);P1=M[1]/nz(M[0])
    A=nodal([Z,u])
    P0s=mul(A,[P0,Z,O]);P1s=mul(A,[P1,-O])
    def vec(t,ps):return [I(ps,t),I([Z]+ps,t)]
    L0,L1=vec(u,P0s),vec(u,P1s)
    R0,R1=vec(v,P0s),vec(v,P1s)
    a0=det(L0,R0);a1=det(L0,R1)+det(L1,R0);a2=nz(det(L1,R1))
    D=nz(a1*a1-4*a2*a0)
    if D<0:return D,[],2
    d=D.sqrt()
    sol=[]
    for sign in [-1,1]:
        s=(-a1+sign*d)/(2*a2);p=P0+P1*s
        E=nz(s*s-4*p)
        att=dict(signal=sign,s=s,p=p,d=E)
        if E>0:
            EE=E.sqrt()
            ps=[(s-EE)/2,(s+EE)/2]
            guards=[g-c for g in ps for c in [Z,O,h,e,u,v,a]]
            att.update(ps=ps,guard=min(abs(t).lower()for t in guards),zeros=[i for i,u in enumerate(guards)if 0 in u])
            # Pair-zero earliest/live literal coefficient checks, independent of original H9.
            L=nodal([Z,u]+ps)
            att.update(iu=I(L,u),iv=I(L,v))
        sol.append(att)
    return D,sol,0

if __name__=="__main__":
    run=0
    for ids in permutations(range(5)):
        args=[R[i]for i in ids]
        discriminant,ss,_=moving(*args)
        assert discriminant>0 and len(ss)==2
        for p in ss:
            assert p["d"]>0 and not p["zeros"]
            run+=1
    assert run==240
    print("120 ordered Jacobi assignments; all 240 symmetric scalar roots real, simple and collision-free")
