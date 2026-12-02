#!/usr/bin/env python3
"""Two rational old banks with a genuine dirty-clock pure physical copy."""
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from math import prod
from pathlib import Path
from sympy import Matrix, Poly, QQ, Rational as Q, cancel

path=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-half-trapezoid-old"
assert sha256((path/"SHA256SUMS").read_bytes()).hexdigest()==(
    "dd16c665a825f6554c46d432f0f6b9e9b2fdedead0cb5fc0d58447b46dd37e3b"
)
spec=spec_from_file_location("half_trapezoid_orig",path/"replay.py")
prior=module_from_spec(spec)
spec.loader.exec_module(prior)
t=prior.t
O,Z=Q(1),Q(0)
eta=Q(-14,69)


def pows(xs,j):
    return [x**j for x in xs]


def times(a,b):
    return [u*v for u,v in zip(a,b)]


def span(c,h,g):
    hp=lambda j:times(pows(c,j),h)
    return [h,hp(1),hp(2),g,hp(3),hp(4)]


def print6(c,rows):
    return [v-x**7/7 for v,x in zip(prior.act(rows,pows(c,6)),c)]


@lru_cache(None)
def first_nine():
    e=prior.nine_and_copies()
    c,h,g,A=(e[k][:9] for k in ("c","h","g","rows"))
    P=Matrix(prior.columns(c,h,g)).T
    assert P==e["P"] and P.rank()==9
    F=span(c,h,g)
    d=F[-2]
    rho=print6(c,A)
    Ad=prior.act(A,d)
    assert prior.rank(F)==6 and prior.rank(F+[rho])==7
    hcoef=(Q(376,28175),Q(-16,245),Q(-412,5635),Q(1384,28175),Q(356,805),Q(11,23))
    assert Matrix(Ad)-eta*Matrix(rho)==Matrix(F).T*Matrix(hcoef)
    nul=P.nullspace()
    assert len(nul)==1
    pivot=prior.univar(nul[0][:6])
    C=Poly(35*t**3-60*t**2+30*t-4,t,domain=QQ)
    K=Poly(1575*t**4-3960*t**3+3418*t**2-1108*t+80,t,domain=QQ)
    H=Poly(23*t**2-38*t+16,t,domain=QQ)
    assert pivot==Poly(t*(t-1)/105,t,domain=QQ)*C and H.discriminant()==-28

    def part(v):
        u,pars=P.gauss_jordan_solve(Matrix(v))
        return prior.univar([p.subs({k:0 for k in pars}) for p in u[:6]])

    D6,Dd=part(pows(c,6)),part(d)
    J=lambda v:v.integrate().as_expr()
    p=pivot.as_expr()
    assert cancel(J(D6)+(t**6-D6.as_expr())*J(pivot)/p-t**7/7
                  -t**3*(t-1)**3*K.as_expr()/(1890*C.as_expr()))==0
    assert cancel(J(Dd)-Dd.as_expr()*J(pivot)/p
                  -2*t**3*(t-1)**3*H.as_expr()/(2835*C.as_expr()))==0
    assert eta*K-Q(4,3)*H==Poly(-Q(6,23)*(5*t-2)**2*(7*t-6)**2,t,domain=QQ)
    assert K.gcd(C)==Poly(1,t,domain=QQ)
    for y in (Q(2,5),Q(6,7)):
        assert pivot.eval(y) and K.eval(y) and y in c and h[c.index(y)]
    print("Exact dirty quotient eta=-14/69; its regular pure tenth contact has only the two inherited double roots.")
    return locals()


def old_ten(y):
    assert y in (Q(2,5),Q(6,7))
    e=first_nine()
    c,h,g,A=(list(e[k]) for k in ("c","h","g","A"))
    c.append(y); h.append(Z); g.append(Z)
    F=Matrix(prior.columns(c,h,g))
    b=Matrix([y**j/j for j in range(1,7)]+[Z]*4)
    row=F.inv()*b
    assert F*row==b and row[-1]==0
    A.append(list(row))
    rho=print6(c,A)[-1]
    assert rho and prior.dot(row,span(c,h,g)[-2])==eta*rho
    return c,h,g,A


def quot11(y):
    c,h,g,_=old_ten(y)
    F=Matrix(prior.columns(c,h,g)).T
    V=F.inv()
    def part(v):
        return prior.univar((V*Matrix(v))[:6])
    Q6=Poly(t**6,t,domain=QQ)-part(pows(c,6))
    Dd=part(span(c,h,g)[-2])
    G=-eta*Q6-Dd
    H=Q6*G.integrate()-Q6.integrate()*G
    return G,H


def fixture(y,a=Q(1,3),b=Q(9,10),rho12=Z,check=True):
    c,h,g,A=old_ten(y)
    for x,i in ((a,11),(b,12)):
        assert x not in c and x
        c.append(x); h.append(Z); g.append(Z)
        d=span(c,h,g)[-2]
        F=prior.columns(c,h,g)
        rhs=[x**j/j for j in range(1,7)]+[Z]*4
        if i==11:
            aux=[v-eta*p for v,p in zip(d,pows(c,6))]
            F=F+[aux]
            rhs=rhs+[-eta*x**7/7]
        else:
            F=F+[pows(c,6),d]
            rhs=rhs+[x**7/7+rho12,eta*rho12]
        M=Matrix(F)
        row=M.inv()*Matrix(rhs)
        assert M*row==Matrix(rhs) and row[-1]
        A.append(list(row))
    d=span(c,h,g)[-2]
    rho=print6(c,A)
    G,H=quot11(y)
    assert G.eval(a) and rho[10]==H.eval(a)/G.eval(a)
    assert rho[-1]==rho12
    Ad=prior.act(A,d)
    pure=(0,7,9,10,11)
    F=span(c,h,g)
    assert all(F[j][i]==0 for i in pure for j in range(6))
    assert all(Ad[i]==eta*rho[i] for i in pure)
    hcoef=first_nine()["hcoef"]
    v=Matrix(Ad)-eta*Matrix(rho)
    assert v==Matrix(F).T*Matrix(hcoef)
    assert prior.rank(F+[rho])==7
    R=Matrix(prior.columns(c,h,g,d=7)).T
    D=R.inv()[:8,:]
    r6=Matrix(prior.columns(c,h,g,d=6)+[d]).T
    assert r6.det()
    mu=D*Matrix(d)
    assert mu[-1]
    assert D*Matrix(F[-2])==mu
    psi=D*Matrix(F[-1])
    assert Matrix.hstack(mu,psi).rank()==2
    assert D*v==hcoef[-2]*mu+hcoef[-1]*psi
    assert all(len(row)==j+1 for j,row in enumerate(A))
    assert c.count(y)==2 and len(set(c))==11
    assert h[c.index(y)] and not h[9]
    assert all(prior.dot(row,pows(c,0))==x for row,x in zip(A,c))
    for i in pure:
        assert Matrix([[c[i]**j for j in range(8)]])*D==Matrix(
            [[O if k==i else Z for k in range(12)]])
    assert prior.rank(F[:5]+[prior.act(A,v) for v in F[:4]])==5

    if check:
        @lru_cache(None)
        def phi(T):
            vs=[prior.act(A,phi(S)) for S in T]
            return [prod((v[i] for v in vs),start=O) for i in range(12)]
        dev=[]
        shallow=[]
        counts=[]
        dims=[]
        for n in range(1,9):
            for T in prior.trees(n):
                v=[a-b/Q(prior.den(T)//n) for a,b in zip(phi(T),pows(c,n-1))]
                if n<=7:
                    assert all(v[i]==0 for i in pure)
                else:
                    assert v[0]==v[7]==0
                if n==8 and all(prior.size(S)<=6 for S in T):
                    shallow.append(v)
                dev.append(v)
            counts.append(len(dev))
            dims.append(prior.rank(dev))
        assert counts==[1,2,4,8,17,37,85,200] and dims==[0,0,0,1,2,4,5,7]
        assert prior.rank(F[:5]+dev[:counts[6]])==5
        assert prior.rank(F[:5]+[times(c,v) for v in F[:5]])==6
        assert prior.rank(F+[times(pows(c,2),d)])==7
        assert prior.rank(F+shallow)==6
        assert prior.rank(F[:4]+shallow+[d])==6
        print(f"y={y}: both actual old decoders pass; all {counts[-1]} original trees; F4..F8={tuple(dims[3:])}; nonzero lambda={mu[-1]}.")
    return locals()


if __name__=="__main__":
    a=fixture(Q(2,5))
    b=fixture(Q(6,7))
    assert (a["rho"][9:11],b["rho"][9:11])==(
        [Q(184,546875),Q(2461,7302393)],[Q(-184,28824005),Q(7153,19978245)])
    assert (a["mu"][-1],b["mu"][-1])==(Q(-11620,2673),Q(-860,127))
    print("Literal nonzero sixth prints and global Ao d - eta rho6 relation on both banks.")
