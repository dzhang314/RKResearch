"""Literal physical p11 realization from the verified true raw-column payments."""
from p11_bound import solve
from ex_front import *
from itertools import combinations

def check0(ex):
    assert 0 in ex and ex.rad()<A("1e-65"),ex

def build(emit=False):
    F,S,raw,R6,vals0=solve()
    mat=F["A"][:];D=F["D"];old=F["old"];Lo=F["L"];Qs=F["Q"];K=F["K6"];eps=F["eps"]
    nodes=old+raw;T=S["T"];M=S["M"];ew=S["e"]
    w=[I(p,O)+eps*p[-1] for i in range(13) for p in [card(nodes,i)]]
    for x in w:nz(x)
    lam=w[6:]
    for r in range(13):
        check0(dot(w,[c**r for c in nodes])-O/(r+1)-(eps if r==12 else Z))
    N=[[e*lam[i]/l for i,e in enumerate(row)]for row,l in zip(M,lam,strict=True)]
    ds=[[sum(lam[j]*T[j]**r*N[j][i]for j in range(7))-lam[i]*T[i]**(r+1)/(r+1)
         for i in range(7)]for r in range(5)]
    eta=[l*v for l,v in zip(lam,ew,strict=True)]
    for i in range(6):nz(eta[i])
    for i,c in enumerate(raw):
        check0(ds[0][i]);check0(ds[1][i]-eta[i])
        check0(ds[2][i]-eta[i]*val(S["etaR"],c))
        check0(sum(eta[j]*N[j][i]for j in range(7))-eta[i]*val(S["etaN"],c))
    V=[[I(mul(F0,p),O)/l for p,l in zip(S["card"],lam,strict=True)]for F0 in Lo]
    k=[val(K,c)for c in raw]
    di=nz(det2(k[:2],V[0][:2]))
    etaCN=[sum(eta[j]*raw[j]*N[j][i]for j in range(7))for i in range(7)]
    for v in (k,V[0],V[1]):
        check0(dot(etaCN,v));check0(dot(ds[3],v))
        for j in range(4):check0(dot(eta,[c**j*x for c,x in zip(raw,v,strict=True)]))
    for j in range(3):check0(dot(eta,[c**j*x for c,x in zip(raw,V[2],strict=True)]))
    high=nz(dot(eta,[c**3*x for c,x in zip(raw,V[2],strict=True)]))
    G=list(zip(*D,strict=True))
    for j,c in enumerate(raw):
        delta=[v[j]-val(f,c)for f,v in zip(Lo,V,strict=True)]
        row=[I(p,c)-sum(N[j][i]*val(p,raw[i])for i in range(j))+sum(v*q[k0]for v,q in zip(delta,Qs,strict=True))
             for k0,p in enumerate(G)]
        mat.append(row+N[j][:j]);check0(sum(mat[-1])-c)
    b=[Z]*12
    for i,v in zip(F["phys"],w[:6],strict=True):b[i]=v
    b+=lam
    assert [len(a)for a in mat]==list(range(19))
    for i,row in enumerate(mat):
        for j in range(i):assert any(0 not in a-s for a,s in zip(row,pad(mat[j],i),strict=True))
    gap=min(abs(nodes[j]-nodes[i]).lower()for i,j in combinations(range(13),2));assert gap>0
    if emit:
        print("19 strict distinct actual rows; 13 live scalar masses; six live first-adjoint entries")
        print("min gaps, masses, eta; actual original row pivot",gap.str(13),
              min(abs(x).lower()for x in w).str(13),min(abs(x).lower()for x in eta[:6]).str(13),di.str(20))
        print("original d0,d1,d2 affine, eta N affine, true eta CN F7 and d3 F7 all paid")
        print("actual fourth high mark is not required and is live",high.str(20))
    F.update(raw=raw,N=N,ds=ds,eta=eta,V=V,k=k,lam=lam,R6=R6)
    return mat,b,F
if __name__=="__main__":build(True)
