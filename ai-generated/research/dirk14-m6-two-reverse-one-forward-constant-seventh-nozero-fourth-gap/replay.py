#!/usr/bin/env python3
"""Two actual nested fourth contacts: no-zero seventh clean and early zero gap."""
from itertools import permutations
from math import isqrt,prod
from flint import fmpz_mod_mpoly_ctx
D=(1,-27,225,-825,1485,-1287,429)

def ev(f,a,p):
    z=0
    for c in reversed(f):z=(z*a+c)%p
    return z
def div(F,a,p):
    c=[0]*(len(F)-1);c[-1]=F[-1]%p
    for j in range(len(c)-2,-1,-1): c[j]=(F[j+1]+a*c[j+1])%p
    assert (a*c[0]+F[0])%p==0
    return c

def Jx(F,a,p):
    return sum(c*pow(a,j+2,p)*pow(j+2,-1,p) for j,c in enumerate(F))%p
perms=tuple(((-1)**sum(s[i]>s[j] for i in range(4) for j in range(i+1,4)),s)
            for s in permutations(range(4)))
def det4(M):
    return sum(sgn*prod(M[i][s[i]] for i in range(4)) for sgn,s in perms)

def trim(f):
    while f and not f[-1]: f.pop()
    return f
def rem(f,g,p):
    f=trim(list(f))
    while len(f)>=len(g):
        k=len(f)-len(g);c=f[-1]*pow(g[-1],-1,p)%p
        for i,x in enumerate(g):f[k+i]=(f[k+i]-c*x)%p
        trim(f)
    return f
def egcd(f,g,p):
    while g:f,g=g,rem(f,g,p)
    return f

def resultant_scalars(F,G,p):
    # Independent Euclidean resultant at full-degree scalar samples.
    s=1
    while len(G)>1:
        m,n=len(F)-1,len(G)-1
        H=rem(F,G,p)
        if not H:return 0
        if m*n%2:s=-s
        s=s*pow(G[-1],m-(len(H)-1),p)%p
        F,G=G,H
    return s*pow(G[0],len(F)-1,p)%p

def H_eval(F,v1,v2,index,p):
    # Evaluate the other variables, keeping one coefficient list.
    L=[0]*(F.degrees()[index]+1)
    for powers,c in F.to_dict().items():
        d=powers[index]
        z=int(c)
        for j,v in (v1,v2):
            z=z*pow(v,powers[j],p)%p
        L[d]=(L[d]+z)%p
    return trim(L)
def samples12(F,G,T,p,degs):
    # Scalar t-resultant check for four deterministic full-degree pairs.
    done=0
    for j in range(2,20):
        a,b=(j+4)%p,(j*3+7)%p
        f=H_eval(F,(0,a),(1,b),2,p)
        g=H_eval(G,(0,a),(1,b),2,p)
        if (len(f)-1,len(g)-1)!=degs:
            continue
        assert int(T(a,b,0,0))%p==resultant_scalars(f,g,p)
        done+=1
        if done==4:break
    assert done==4
def samples_u(F,G,S,p):
    done=0
    for a in range(3,20):
        f=H_eval(F,(0,a),(2,0),1,p)
        g=H_eval(G,(0,a),(2,0),1,p)
        if len(f)!=6 or len(g)-1!=G.degrees()[1]:
            continue
        assert int(S(a,0,0,0))%p==resultant_scalars(f,g,p)
        done+=1
        if done==4:break
    assert done==4

for p in (1237,1361,202751,202987):
    assert all(p%i for i in range(2,isqrt(p)+1)) and (2*3*5*7*429)%p
    Ctx=fmpz_mod_mpoly_ctx.get(("r","u","t","x"),modulus=p)
    r,u,t,x=Ctx.gens()
    H=1+r*r-4*r;g=-r*(1+r)
    W0=3*g**4*H-4*(1+r)*g**3*H**2+6*r*g*g*H**3
    guard=r**15*(r-1)**17*(2*r-1)**10*(r-2)**5
    lead=429*r**3*(r-1)*(2*r*r+r+2)
    reprod=(t-u)*(t-r*u)
    reprodz=reprod*(H*t-g*u)
    roots=[a for a in range(p) if ev(D,a,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    dig=[[],[],[],[]]
    def at(P,y):
        return sum(c*y**i for i,c in enumerate(P))
    def Jof(F,n):
        ans=[Ctx.constant(0) for _ in range(n)]
        for (h,k,j,l),b in F.to_dict().items():
            ans[l+1]+=int(b)*pow(l+1,-1,p)*r**h*u**k*t**j
        return ans
    def coeff(F):
        assert F.degrees()[1:]==(0,0,0)
        a=F.to_dict()
        return [int(a.get((i,0,0,0),0)) for i in range(F.degrees()[0]+1)]
    for a in roots:
        P=div(D,a,p)
        U=Ctx.constant(0);ds=[]
        for b in roots:
            if b==a:continue
            d=(Jx(div(P,b,p),a,p)-Jx(P,a,p)*pow(a-b,-1,p))%p
            ds.append(d);assert d
            L=Ctx.constant(1);den=1
            for e in roots:
                if e not in (a,b):L*=x-e;den=den*(b-e)%p
            U-=pow(d*den,-1,p)*L
        U=[int(U.to_dict().get((0,0,0,i),0)) for i in range(5)]
        assert len(ds)==5
        F1=sum(c*u**j*((2*r-1)*r**j-r**3*(2-r)) for j,c in enumerate(P))
        F2=sum(c*u**j*((2*r-1)*g**j*H**(5-j)-W0) for j,c in enumerate(P))
        R0,err=divmod(F1.resultant(F2,"u"),guard)
        assert err.is_zero() and R0.degrees()==(38,0,0,0) and R0.gcd(lead).is_one()
        R=coeff(R0)
        assert len(egcd(R,coeff(lead),p))==1
        M=(x-u)*(x-r*u)*(H*x-g*u)*(x-t)
        C=r*g*u**3*t
        WH=C*H*at(P,x)-M*(C*P[-1]*x+H*P[0])
        assert WH.degrees()[3]<=4
        J=Jof(WH,6)
        ju,jv,jt=at(J,u),at(J,r*u),at(J,t)
        pu,pv,pt=at(P,u),at(P,r*u),at(P,t)
        F4=jt*pu*pv*(r*u-u)+pt*(ju*pv*(t-r*u)+jv*pu*(u-t))
        F4,E=divmod(F4,reprod)
        assert E.is_zero() and F4.degrees()==(11,15,6,0)

        cases=(("clean",[P,[0]+P,[0]+U,[0,0]+U],6,(15,12,3,0),(123,117,0,0),1194),
               ("zero",[Jof(x*M,7),[0]+P,[0,0]+P,[0,0,0]+P],8,(24,21,6,0),(209,197,0,0),1973))
        for which,cols,powH,degs,inner_deg,outer_deg in cases:
            mat=[tuple(at(F,z) for F in cols) for z in (u,r*u)]
            mat.append(tuple(sum(c*(g*u)**i*H**(powH-i) for i,c in enumerate(F)) for F in cols))
            mat.append(tuple(at(F,t) for F in cols))
            G,E=divmod(det4(mat),reprodz)
            assert E.is_zero() and G.degrees()==degs
            T=F4.resultant(G,"t")
            assert T.degrees()==inner_deg
            samples12(F4,G,T,p,(6,degs[2]))
            S=F1.resultant(T,"u")
            assert S.degrees()==(outer_deg,0,0,0) and R0.gcd(S).is_one()
            assert len(egcd(R,coeff(S),p))==1
            samples_u(F1,T,S,p)
            dig[1 if which=="clean" else 2].append(coeff(S)[-1])
        dig[0].append(R[-1]);dig[3].extend(ds)
    print(f"{p}: 6 guards, both nested gcds 6/6, 30 residue guards; "
          f"leading/guard products {tuple(prod(v)%p for v in dig)}",flush=True)
