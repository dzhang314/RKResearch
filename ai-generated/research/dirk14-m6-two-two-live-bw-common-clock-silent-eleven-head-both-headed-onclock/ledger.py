#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
from math import comb,isqrt,prod
from sys import argv
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
C=(-50,75,-34,5)
assert tuple(Q(j*(-1)**(7-j)*comb(7,j)*comb(7+j,j),56) for j in range(1,8))==D

def evalp(f,t,q):
    if direct:return sum(z*pow(t,j,q) for j,z in enumerate(f))%q
    ans=0
    for a in reversed(f):ans=(ans*t+a)%q
    return ans

def syn(f,x,q):
    g=[0]*(len(f)-1);g[-1]=f[-1]%q
    for j in range(len(g)-2,-1,-1):g[j]=(f[j+1]+x*g[j+1])%q
    assert (f[0]+x*g[0])%q==0
    return g

for q,m,n in ((14759,5641,13189),(26903,14743,21958)):
    assert q>56 and all(q%d for d in range(2,isqrt(q)+1))
    assert D[-1]%q and C[-1]%q
    ss=[s for s in range(q) if evalp(C,s,q)==0]
    ts=[t for t in range(q) if evalp(D,t,q)==0]
    assert len(ss)==3 and len(ts)==6 and not ({0,1}&set(ts))
    assert all(evalp(tuple(j*v for j,v in enumerate(C) if j),s,q) for s in ss)
    assert all(evalp(tuple(j*v for j,v in enumerate(D) if j),t,q) for t in ts)
    iv=lambda t:pow(t%q,-1,q)
    traced=[];primitive=[]
    for S in ss:
        assert all(v%q for v in (2*S-4,6-S,2*S-3,5*S-6))
        b=(3*S-5)*iv(2*S-4)%q; a=(S-b)%q; P=S*S*iv(6-S)%q
        assert a*b%q==P and len({0,a,b,1})==4
        phi=lambda x:(x**4*iv(4)-S*x**3*iv(3)+P*x*x*iv(2))%q
        ell=lambda x:(-S+(4*S-3)*x)*iv(5*(2*S-3))%q
        assert phi(a) and phi(1) and (ell(b)-b+1)%q==0
        x=(3*b-2)%q
        assert len({0,a,b,1,x})==5
        p=(0,-P,S+P,-S-1,1)
        if direct:
            f=sum((Q(z*x**(j+2),(j+1)*(j+2)) for j,z in enumerate(p)),Q(0))
            m2=f.numerator*iv(f.denominator)%q
        else:
            m2=evalp((0,0)+tuple(z*iv((j+1)*(j+2))%q for j,z in enumerate(p)),x,q)
        assert m2
        primitive.append(m2)
        for theta,eta in product(ts,repeat=2):
            if theta==eta:continue
            g=(1-theta)*iv(b)%q
            ca=(1-g*a)%q;c1=(1-g)%q
            # This is also the actual characteristic-zero no-formal-collision
            # certificate for a and c in the both-headed case.
            assert g and ca not in (theta,eta) and c1 not in (theta,eta)
            if direct:
                f=lambda t:evalp(D,t,q)*iv((t-theta)*(t-eta))%q
            else:
                d=syn(syn(D,theta,q),eta,q)
                f=lambda t:evalp(d,t,q)
            val=(phi(a)*f(c1)-phi(1)*f(ca))%q
            assert val
            traced.append(val)
    assert len(traced)==90 and prod(traced)%q==m
    assert len(primitive)==3 and prod(primitive)%q==n
    print(f"{q}: 90 true exterior noncollisions and nonzero constant-residual determinants, norm {m}.")
    print(f"{q}: three exact resonant J²p values {primitive}, norm {n}.")

nr=0; null=0
def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),Q(0))
for s,x,d,h0,t1,t2 in product((Q(1,2),Q(6,7)),(Q(2,5),Q(3,7)), (Q(-3,10),Q(1,5)),
                            (Q(3,8),Q(-7,9)),(Q(4,7),Q(-5,9)),(Q(3,11),Q(-2,7))):
    q=x-s-d;assert q and x!=s and d
    for tx in (Q(0),Q(3,7),t1*t2/q):
        c=[s,x,x]
        L=[[d,Q(0),Q(0)],[t1,Q(0),Q(0)],[tx,t2,Q(0)]]
        un=[h0,Q(-3,11),Q(2,5)]
        adv=lambda a:[dot(r,a) for r in L]
        v=adv(un);v2=adv(v)
        if direct:
            u2=adv([zz*t for zz,t in zip(un,c)])
            Qv=[t*z-z2-z3 for t,z,z2,z3 in zip(c,v,u2,v2)]
        else:
            Qv=[sum(((c[i]-c[j])*L[i][j]*un[j] for j in range(i)),Q(0))-v2[i] for i in range(3)]
        lq=adv(Qv)
        assert Qv[0]==-d*d*h0 and Qv[1]==q*v[1]!=0
        assert Qv[2]==q*tx*h0-t2*v[1]
        assert lq[2]+d*d*Qv[2]/q==(q-d*d/q)*t2*v[1]
        # For the separate true ordinary P, initial P=0. The equal x copies
        # and zero diagonals pay simultaneous L²P,L³P at both actual outputs.
        P=[Q(0),Q(-2,7),Q(11,13)]
        LP=adv(P);L2=adv(LP);L3=adv(L2)
        assert LP[1]==0 and LP[2]==t2*P[1]!=0
        assert L2[1:]==L3[1:]==[0,0]
        null+=not Qv[2];nr+=1
assert null
print(f"{nr} signed same-clock resonance controls, including {null} with zero second Q and no division there.")
