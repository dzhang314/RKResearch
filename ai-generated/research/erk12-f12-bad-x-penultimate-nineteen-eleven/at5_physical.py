"""Literally assemble strict physical rows and audit all original order-11 covariances."""
from at5_bound import A,nz,zr,solve

def build(emit=False):
    S,old,L,F,P=solve()
    A0,D,Q,ids=F;O=A(1);Z=A(0)
    c,t,e,M=(S[u]for u in ("c","t","e","M"))
    masses=S["masses"]
    b=[Z]*12
    for i,w in zip(ids,masses[:6],strict=True):b[i]=w
    split=-(abs(b[9])+1)
    lam=masses[6:11]+[split,masses[11]]
    b[9]-=split;b+=lam
    assert b[9]>0 and split<0
    nz(sum([b[9],split]))
    for i in range(12):zr(sum(w*s**i for w,s in zip(masses,S["scalar"],strict=True))-O/(i+1))
    for v in lam:nz(v)
    dot,integ,ev=(S[u]for u in ("dot","integ","ev"))
    kw,ws=S["kw"],S["oldpayout"]
    for u,v in zip(kw[:6],ws[:6],strict=True):zr(u-v)
    V=[[x/y for x,y in zip(v,lam,strict=True)] for v in S["payout"]]
    assert 0 not in (kw[0]*S["payout"][0][1]-kw[1]*S["payout"][0][0])
    for i,p in enumerate(L):
        for j in range(6 if i<2 else 5):
            zr(dot(S["payout"][i],[v**j for v in c])-integ([Z]*j+p))
        for j in range(3 if i<2 else 2):
            zr(dot(S["payout"][i],[w*v**j for w,v in zip(e,c,strict=True)]))
    N=[[M[j][i]*lam[i]/lam[j]for i in range(7)]for j in range(7)]
    for j in range(7):
        for i in range(j,7):assert N[j][i]==Z
    assert 0 not in N[6][5] and any(0 not in x for x in N[5][:5])
    eta=[v*w for v,w in zip(e,lam,strict=True)]
    for r in range(3):zr(dot(kw,[e[i]*c[i]**r for i in range(7)]))
    ds=[[sum(lam[j]*t[j]**r*N[j][i]for j in range(7))-lam[i]*t[i]**(r+1)/(r+1)for i in range(7)]for r in range(4)]
    En=[sum(eta[j]*N[j][i]for j in range(7))for i in range(7)]
    Etn=[sum(eta[j]*t[j]*N[j][i]for j in range(7))for i in range(7)]
    for i in range(7):
        zr(ds[0][i]);zr(ds[1][i]-eta[i]);zr(ds[2][i]-eta[i]*S["aa"][i])
        zr(En[i]-eta[i]*S["bb"][i])
    for w in ([ev(S["K6"],u)for u in c],*V[:2]):
        zr(dot(ds[3],w));zr(dot(Etn,w))
    Dcols=list(zip(*D,strict=True))
    A1=A0[:]
    for i,v in enumerate(c):
        extra=[V[j][i]-ev(l,v)for j,l in enumerate(L)]
        row=[integ(list(p),v)-sum(N[i][k]*ev(p,c[k])for k in range(i))+sum(a*q[j]for a,q in zip(extra,Q,strict=True))
             for j,p in enumerate(Dcols)]
        A1.append(row+N[i][:i]);zr(sum(A1[-1])-v)
    assert [len(r)for r in A1]==list(range(19))
    def pad(p,k):return p+[Z]*(k-len(p))
    assert all(any(0 not in a-b for a,b in zip(pad(p,19),pad(q,19),strict=True))
               for i,p in enumerate(A1)for q in A1[:i])
    if emit:
        print("literal nineteen distinct strictly explicit rows; actual earlier bad x is the separate raw penultimate")
        print("separate signed old/raw x masses; raw x has true incoming and outgoing coefficients")
        print("all direct weighted primitive marks, original d0,d1,d2, eta N and d3, eta TN paired closures")
    return A1,b,dict(D=D,Q=Q,old=old,ids=ids,c=c,ds=ds,eta=eta,rawx=17,oldx=9)

if __name__=="__main__":build(True)
