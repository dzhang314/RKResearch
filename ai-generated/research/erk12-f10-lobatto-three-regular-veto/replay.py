"""Charged first primitive of a nine-slot four-contact Lobatto7 layout."""
from fractions import Fraction as Q
from itertools import combinations, permutations
import sympy as S
from flint import fmpz_mod_poly_ctx

Gc=[-1,20,-120,300,-330,132]
Vs=[40,-45,12]
An=[1000,-1840,1215,-345,36]
Ad=[16200,-47000,55415,-34020,11475,-2016,144]
P12=sum(Q(c,132)*(Q(1,i+7)-Q(1,i+8))for i,c in enumerate(Gc))
assert P12>0
Cc=-Q(13,42)*P12

def proof(p,do=False):
    fp=fmpz_mod_poly_ctx(p);X=fp([0,1]);X2=X-2;one=fp([1])
    entries=fp(Gc).roots()
    if len(entries)!=5 or any(m!=1 for _,m in entries):return None
    nodes=sorted(int(r)for r,_ in entries)
    if any(r in (0,1)for r in nodes):return None
    mult=lambda ns:S.prod(X-r for r in ns)
    N7=X*(X-1)*mult(nodes)
    def fq(q):return int(q.numerator)*pow(q.denominator,-1,p)%p
    def J(P,u):
        return sum(int(P[n])*pow(n+1,-1,p)*pow(u,n+1,p) for n in range(P.degree()+1))%p
    def qm(Q,u):return J(Q,u)
    lam={}
    for u in nodes:
        C,rem=divmod(N7,X-u);assert not rem
        lam[u]=J(C,1)*pow(int(C(u)),-1,p)%p
        assert lam[u]
    sigma_num=fp(Vs)*fp(An)
    sigma_den=X*fp(Ad)
    passn=0; fail=[]
    denom_units=0
    for c1,c2,c3 in permutations(nodes,3):
        others=[u for u in nodes if u not in (c1,c2,c3)]
        mon=c1*sigma_num-c2*sigma_den
        if mon.degree()!=7:fail.append((c1,c2,c3,"degree"));continue
        try:
            i0=X.inverse_mod(mon);i2=X2.inverse_mod(mon)
        except ValueError:
            fail.append((c1,c2,c3,"denominator"));continue
        assert (X*i0)%mon==(X2*i2)%mon==one
        assert all(int(c)%p!=0 for c in (c1,c2,c3))
        denom_units+=1
        aa=(fp(Vs)*i2*i2*pow(15,-1,p))%mon
        bb=(2*i0)%mon
        va=(aa*X)%mon
        omega=(va**3*(3*va**2-15*va+20)*pow(16,-1,p))%mon
        Ap=(c1*aa)%mon;Bp=(c1*bb)%mon
        def ev(P,z):
            r=fp([0])
            for j in range(P.degree(),-1,-1):r=(r*z+P[j])%mon
            return r
        C3=X*(X-c1)*(X-c2)
        C4=C3*(X-c3)
        Z=((C3**2)*(X-c3)).derivative()
        P5=X*mult([1,(1-c1)%p,(1-c2)%p,(1-c3)%p])
        for u,v in (others,others[::-1]):
            zeta=-J(P5,(1-u)%p)
            d0=lam[u]*int(C4(u))*zeta*(u-v)%p
            F=C4*(X-v)*(d0*(X-u)+fq(Cc))-(d0*pow(7,-1,p))*Z
            assert F.degree()<=5
            g=ev(F,Ap)-omega*ev(F,Bp)
            if g.gcd(mon)==one:passn+=1
            else:fail.append((c1,c2,c3,u,v, g.gcd(mon).degree()))
    if do:print("prime",p,"roots",nodes,"unit moduli",denom_units,"full passes",passn,"fail",fail)
    return nodes,denom_units,passn,fail


def symbolic():
    T,X=S.symbols("Theta X")
    vf=sum(z*T**j for j,z in enumerate(Vs))
    av=vf/(15*(T-2)**2);bv=2/T;v=T*av
    w=v**3*(3*v*v-15*v+20)/16
    P=X**2*(X-1)**2
    L=lambda h:S.cancel(h.subs(X,av)-w*h.subs(X,bv))
    rt=S.cancel(L(S.diff(P*X,X))/L(S.diff(P,X)))
    U=sum(z*T**j for j,z in enumerate(An))
    V=sum(z*T**j for j,z in enumerate(Ad))
    assert S.cancel(rt-vf*U/(T*V))==0
    for k in range(5):
        p=sum(Q(a,132)*X**j for j,a in enumerate(Gc))
        assert S.integrate(p*X**(k+1)*(1-X),(X,0,1))==0
    assert P12==Q(1,9513504) and Cc==-Q(1,30735936)
    print("Exact old σ equation, Lobatto7 orthogonality and degree-12 defect 1/9513504")

def omitted(p,nodes):
    fp=fmpz_mod_poly_ctx(p);T=fp([0,1])
    count=0
    for cs in combinations(nodes,3):
        P=T-1
        for c in cs:P*=T-(1-c)
        for u in nodes:
            if u in cs:continue
            q=(1-u)%p
            a=sum(int(P[k])*pow(k+1,-1,p)*pow(q,k+1,p)for k in range(5))
            assert a%p
            count+=1
    assert count==20
    # Independent optional support check at every nonzero interior
    # target over *all* four-element subsets, not just the old contacts.
    count=0
    for src in combinations([0,1]+nodes,4):
        P=S.prod(T-c for c in src)
        for q in nodes:
            a=sum(int(P[k])*pow(k+1,-1,p)*pow(q,k+1,p)for k in range(5))
            assert a%p
            count+=1
    assert count==175

if __name__=="__main__":
    symbolic()
    r=proof(653)
    assert r==([66,178,327,476,588],60,120,[])
    print("Split prime 653: 60 full degree-seven mesh moduli, both denominators units, all 120 Λ gates are units")
    omitted(653,r[0])
    print("All 20 no-prior-origin first aliases nonzero; 175 independent four-site tests also nonzero")
