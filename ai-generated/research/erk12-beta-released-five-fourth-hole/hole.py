"""One physical e-hole, fourth true source and two independent actual V10 nulls."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-released-five-three-actuators'))
from release import *
E=Q(1,2)
D0=list(map(Q,['1/10','1/3','2/5']))
D3=Q(11,25)
TAIL=list(map(Q,['3/5','2/3','4/5','17/20','19/20']))
def build():
    raw=exact();old,_,_,_,_,B,m,w,_,_=raw
    A=[list(a)for a in old[:9]]
    Cc=[sum(a,F(0))for a in A]
    x,y=Cc[7:9];E0=F(str(E))
    H0=lambda c:c*pe(J,c)
    assert H0(x)and not H0(y)and H0(E0)
    G=shape(A,T5);M=list(G.values())
    alpha=[(eq(A[7],G[t][:7])-x**size(t)/size(t))/H0(x)for t in T5]
    assert any(alpha) and all(not v for t,v in zip(T5,alpha,strict=True)if size(t)<=4)
    rr=[rect(M,[F(Q(1,i)if size(t)==i else 0)for t in T5],9,F,True)for i in range(1,6)]
    hh=rect(M,alpha,9,F,True)
    def analytic(q):
        return [sum(a*q**(i+1)for i,a in enumerate(c[:5]))+H0(q)*c[-1]
                for c in zip(*rr,hh,strict=True)]
    def padF(r,w):return r+[F(0)]*(w-len(r))
    assert analytic(x)==padF(A[7],9) and analytic(y)==padF(A[8],9)
    assert analytic(E0)!=padF(B,9)
    starts=[];mods=[];scalar=[F(0),x,y]
    def ordrow(q):
        out=padF(analytic(q),len(A))
        for d,coeff in mods:
            v=prod(q-c for c in coeff)
            for k,u in enumerate(d):out[k]+=v*u
        A.append(out);Cc.append(q);scalar.append(q)
    def v5source():
        n=len(A)-1;assert n>=9
        X5=shape(A,T5)
        a=rect(M,[-f[n]for f in X5.values()],9,F,True)+[F(0)]*(n-9)+[F(1)]
        assert all(not eq(a,f)for f in X5.values())
        return a
    for k in D0:
        ordrow(F(str(k)))
        a=v5source()
        starts.append(a);mods.append((a,list(scalar)))
    X6=shape(A,T6)
    assert [rank([v[:j]for v in X6.values()])for j in (9,10,11,12)]==[9,10,11,12]
    raw6=[ [eq(a,v[:len(a)])for v in X6.values()] for a in starts]
    assert rank(raw6)==3
    old_residual=s.Matrix([[Q(str((v[i]-Cc[i]**(size(t)-1)).a[0]))
                             for i in range(1,7)]for t,v in X6.items()])
    omega,=old_residual.nullspace()
    assert sum(a*Q(str(H0(c).a[0]))for a,c in zip(omega,Cc[1:7],strict=True))==Q(1,88)
    # This physically honest B6 is a separate e-hole of the polynomial
    # continuation and has actual later donor use, but both S weights 0.
    A.append(padF(B,len(A)));Cc.append(E0);Eind=len(A)-1
    assert Eind==12
    a=v5source();e_tap=a;mods.append((a,list(scalar)))
    ordrow(F(str(D3)))
    X6=shape(A,T6)
    assert [rank([v[:j]for v in X6.values()])for j in (12,13,14)]==[12,12,12]
    a=rect([f[:12]for f in X6.values()],[-f[-1]for f in X6.values()],12,F,True)+[F(0),F(1)]
    assert all(not eq(a,f)for f in X6.values())
    assert any(eq(a,v)for t,v in shape(A,catalog(7)).items()if size(t)==7)
    w3=a
    mods.append((a,list(scalar)))
    for c in TAIL:ordrow(F(str(c)))
    assert len(A)==19 and len(scalar)==12 and [sum(a,F(0))for a in A]==Cc
    assert A[14][12] and A[14][13]
    # A final genuine size-eleven-only perturbation; it ignores the e
    # hole. This is based on the raw eleven scalar donors then available.
    idx=[0]+list(range(7,12))+list(range(13,19))
    def cw(u,i):
        return prod(u-Cc[j]for j in i if Cc[j]!=u)
    oldidx=idx[:-1]
    d=[(Cc[i]/cw(Cc[i],oldidx)if i in oldidx else F(0))for i in range(18)]
    assert any(d)and not d[12] and not sum(d)
    A[-1]=[u+v for u,v in zip(A[-1],d,strict=True)]
    assert [sum(a,F(0))for a in A]==Cc
    U=[1/cw(Cc[i],idx)if i in idx else F(0)for i in range(19)]
    V=[v*c for v,c in zip(U,Cc,strict=True)]
    assert not U[12]and not V[12]
    log('Exact fourth actuator: V6 rank full 12 before e, e then d3 add no new V6; d3 true size-seven difference.')
    log('Three ordinary size-six actuators + received real e tap + independent fourth size-seven actuator.')
    return A,Cc,U,V,B,d,m,e_tap,w3,starts
def full(r):
    A,c,U,V,B,d,m,e_tap,w3,starts=r
    S=shape(A,catalog(10))
    assert len(S)==1205
    assert all(not(eq(U,u)or eq(V,u))for u in S.values())
    assert all(not eq(d,u[:-1])for t,u in S.items()if size(t)<=9)
    assert all(eq(A[12],S[t][:12])==c[12]**size(t)/size(t)for t in T6)
    r=((),)*9
    assert eq(d,S[r][:-1])==1
    t=(r,);v=((),)*10
    T=shape(A,list(S)+[t,v])
    assert not eq(U,T[v])and eq(V,T[v])==1 and eq(U,T[t])
    log('Both full actual V10 carrier directions survive all 1205, and no combination survives V11.')
    return r
if __name__=='__main__':full(build())
