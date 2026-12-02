#!/usr/bin/env python3
"""Split-site projective rank debit for the genuine constant-R first11 ingress."""
from itertools import combinations, permutations
from flint import nmod_mat, nmod_poly


PRIMES=(479,1013,1549)
DCO=(-1,20,-120,300,-330,132)
PERM=tuple(((-1)**sum(s[i]>s[j] for i in range(4) for j in range(i+1,4)),s)
           for s in permutations(range(4)))

def exps(degree):
    return [(a,b,degree-a-b) for a in range(degree+1) for b in range(degree-a+1)]

def times(a,b,p):
    c={}
    for (i,j,k), x in a.items():
        for (r,s,t), y in b.items():
            n=(i+r,j+s,k+t)
            c[n]=(c.get(n,0)+x*y)%p
    return {n:c[n] for n in c if c[n]}

def minors(rows,p):
    out=[]
    for q in combinations(rows,4):
        d={}
        for sg,sigma in PERM:
            u={(0,0,0):sg}
            for j,col in enumerate(sigma):
                lin={(1,0,0):q[j][col][0],(0,1,0):q[j][col][1],(0,0,1):q[j][col][2]}
                u=times(u,lin,p)
            for n,t in u.items():
                d[n]=(d.get(n,0)+t)%p
        if any(d.values()):
            out.append(d)
    return out

def dot(xs,ys,p):
    return sum(x*y for x,y in zip(xs,ys))%p

def check(p):
    poly=lambda a:nmod_poly(a,p)
    X=poly([0,1])
    J=lambda A:poly([0]+[int(a)*pow(j+1,-1,p)%p for j,a in enumerate(A.coeffs())])
    D=poly(list(DCO)); F=X*D; f=J(F); base=(X-1)*F
    roots=sorted(x for x in range(p) if not D(x))
    assert len(roots)==D.degree()==5 and all(D.derivative()(x) and f(x) for x in roots)
    assert set(roots).isdisjoint({0,1})
    lam={}
    for z in roots:
        L,r=divmod(base,X-z); assert not r and L(z)
        lam[z]=L*pow(int(L(z)),-1,p)
    for x in roots:
        zs=[z for z in roots if z!=x]
        P,rem=divmod(D,X-x); assert not rem
        P*=pow(132,-1,p)
        assert all(P.derivative()(z) for z in zs)
        C=J(X*P)(x)
        assert C
        sm={z: J(lam[z])-f*(J(lam[z])(x)/f(x)) for z in roots}
        u={z:int(sm[x](z)) for z in zs}
        assert all(u.values())
        E5={}
        for z in zs:
            K,r=divmod(X*P,X-z); assert not r and K(z)
            K*=pow(int(K(z)),-1,p)
            E5[z]=K-X*P*(J(K)(x)/C)
            assert E5[z].degree()<=5 and not J(E5[z])(x)
        N={a:J(E5[a]) for a in zs}
        ell=lambda a:(1,a,a*a%p)
        invu={a:pow(u[a],-1,p) for a in zs}
        bal=[]
        for a in zs[1:]:
            bal.append([tuple(((-invu[b] if b==zs[0] else invu[b] if b==a else 0)*z)%p
                              for z in ell(b)) for b in zs])
        wn={a:pow(int(P.derivative()(a))*u[a]%p,-1,p) for a in zs}
        for power in (0,1):
            bal.append([tuple(sum(wn[z]*z**power*int(N[a](z))*ell(z)[j] for z in zs)%p
                              for j in range(3)) for a in zs])
        for power in (0,1):
            bal.append([tuple(sum(wn[z]*a**power*int(sm[a](z))*ell(z)[j] for z in zs)%p
                              for j in range(3)) for a in zs])
        ms=minors(bal,p)
        ell_poly={z:dict(zip(((1,0,0),(0,1,0),(0,0,1)),ell(z))) for z in zs}
        delta={}
        for a in zs:
            term={(0,0,0):1}
            for b in zs:
                if b!=a:
                    term=times(term,ell_poly[b],p)
            delta[a]=term
        Lags={}
        for z in zs:
            K,rem=divmod(P,X-z)
            assert not rem
            Lags[z]=K*pow(int(P.derivative()(z)),-1,p)
        def add_scaled(out,polyn,scale):
            for m,c in polyn.items():
                out[m]=(out.get(m,0)+scale*c)%p
        def trans(matrix, power, count):
            ans=[{} for _ in range(count)]
            for z in zs:
                for a in zs:
                    wt=u[a]*invu[z]*pow(a,power,p)*int(matrix[a](z))%p
                    pp=times(ell_poly[z],delta[a],p)
                    for j in range(count):
                        add_scaled(ans[j],pp,wt*int(Lags[z][j]))
            return ans
        Sa,Sb=trans(N,0,2)
        ga=[]
        for power in (0,1):
            T0,T1,T2=trans(sm,power,3)
            out=times(T0,times(Sb,Sb,p),p)
            add_scaled(out,times(T1,times(Sa,Sb,p),p),-1)
            add_scaled(out,times(T2,times(Sa,Sa,p),p),1)
            ga.append(out)
        tgt=exps(13)
        rs=[]
        for M in ms:
            for i,j,k in exps(9):
                rs.append([M.get((a-i,b-j,c-k),0) for a,b,c in tgt])
        for G in ga:
            for i,j,k in exps(1):
                rs.append([G.get((a-i,b-j,c-k),0) for a,b,c in tgt])
        rank=nmod_mat(rs,p).rank()
        assert (len(ms),len(rs),rank,len(tgt))==(25,1381,105,105)
        print(p,x,'minors',len(ms),'rank',rank,'of',len(tgt),flush=True)
if __name__=="__main__":
    for p in PRIMES:check(p)
