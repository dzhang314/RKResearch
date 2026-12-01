#!/usr/bin/env python3
"""Two cubic h anchors, three separated f rows, genuine quiet row at 1."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod
from sympy import Poly, QQ, Rational as Q, symbols, sqrt

K=QQ.algebraic_field(sqrt(2))
t=symbols("t")
pt=lambda p:Poly(p,t,domain=K)
Z,O=K.zero,K.one
J=lambda f,u: pt(f).integrate().rep.eval(u)
scalar=lambda a: K.convert(a)
out=K.to_sympy
poly=lambda coeff:Poly.from_list([out(a)for a in coeff],t,domain=K)
def card(nodes):
    return [pt(1).mul_ground(O/prod((x-y)for y in nodes if x!=y))*
            prod((poly([O,-y])for y in nodes if x!=y),start=pt(1))for x in nodes]
dot=lambda a,b:sum((i*j for i,j in zip(a,b)),Z)
evalp=lambda P,u:P.rep.eval(u)
P2=lambda c:poly([O,-c,Z])


def fixture():
    a,b=scalar(-1),scalar(2)
    r,z,v=map(scalar,[Q(1,4),Q(4,5)-sqrt(2)/10,Q(4,5)+sqrt(2)/10])
    X=[Z,a,b,r,z,v,O]
    S=[Z,r,z,v,O]
    C3=pt(t)*poly([O,-r])*poly([O,-z])
    C4=C3*poly([O,-v])
    C5=C4*poly([O,-O])
    assert J(C4,O)==J(C4*pt(t),O)==J(C5,O)==Z
    w=[J(P,O)for P in card(S)]
    assert w[-1]==Z and all(w[:4])
    P3=C4.exquo(pt(t))
    cofs=[w[j]*evalp(P3.diff(),u) for j,u in enumerate(S)if 1<=j<=3]
    q=[Z]+[cofs[0]/cf for cf in cofs]+[Z]
    assert dot(w,q)==dot(w,[u*f for u,f in zip(S,q)])==Z
    Hslope=(J(C3,z)/q[2]-J(C3,r))/(z-r)
    # L_r=(u0,0) on the anchors; unit slope in the first anchor.
    u0=-r**3/(scalar(6)*evalp(P2(r),a))
    u1=O
    v1=(Hslope-u1*evalp(C3,a))/evalp(C3,b)
    assert Hslope and u0 and v1
    ha=a**3/scalar(6);hb=-ha*u1/v1
    fr=ha*u0
    LL=lambda P,y:(u0+u1*(y-r))*evalp(P,a)+v1*(y-r)*evalp(P,b)
    A=[[Z]]
    B0=LL(C3,r)-J(C3,r)
    def offrow(j,B=Z):
        u,qj=S[j],q[j]
        return [J(P,u)+qj*(B*K.convert(P.nth(3))-LL(P,u))for P in card(S[:j+1])]
    A.extend([offrow(1),offrow(2),offrow(3,B0),w])
    def action(j,P,add=True):
        return dot(A[j],[evalp(P,u)for u in S])+(q[j]*LL(P,S[j]) if add else Z)
    interp=lambda vals:sum((P.mul_ground(g)for P,g in zip(card(S[1:4]),vals)),start=pt(0))
    K4=interp([(action(j,pt(t**4))-S[j]**5/scalar(5))/q[j]for j in range(1,4)])
    K5=interp([(action(j,pt(t**5))-S[j]**6/scalar(6))/q[j]for j in range(1,4)])
    R0=interp([dot(A[j],q)/q[j]for j in range(1,4)])
    R1=interp([dot(A[j],[u*g for u,g in zip(S,q)])/q[j]for j in range(1,4)])
    assert K4.degree()<=1 and R0.degree()<=1
    h=[Z,ha,hb]+[Z]*4
    f=[Z]*3+[g*fr for g in q[1:]]
    rows=[[Z],[a/scalar(2),a/scalar(2)],
          [J(P,b)+hb*K.convert(P.nth(2))for P in card(X[:3])]]
    for j in range(1,5):
        k=S[j]
        rows.append([A[j][0],q[j]*(u0+u1*(k-r)),q[j]*v1*(k-r)]+A[j][1:])
    assert all(len(row)==i+1 for i,row in enumerate(rows))
    zeros=[Z]*7
    act=lambda P:[dot(row,P)for row in rows]
    cp=lambda n:[x**n for x in X]
    mul=lambda p,q:[a*b for a,b in zip(p,q)]
    assert act(cp(0))==X
    assert act(X)==[u**2/scalar(2)for u in X]
    assert h==[a-b/scalar(3)for a,b in zip(act(cp(2)),cp(3))]
    ah=act(h); ach=act(mul(X,h))
    assert ah[:3]!=zeros[:3] and ah[3:]==f[3:]
    assert all(ach[j] == q[j-2]*(ha*a*(u0+u1*(X[j]-r))+hb*b*v1*(X[j]-r)) for j in range(3,7))
    assert all(f[3:6])
    for j in range(1,5):
        for d in range(6):
            assert action(j,pt(t**d))==S[j]**(d+1)/scalar(d+1)+q[j]*(
                B0*int(d==3)+evalp(K4,S[j])*int(d==4)+evalp(K5,S[j])*int(d==5))
        assert dot(A[j],q)==q[j]*evalp(R0,S[j])
        assert dot(A[j],[u*g for u,g in zip(S,q)])==q[j]*evalp(R1,S[j])
    assert rows[-1][-1]==Z
    # Prove the stated real ordering with rational bounds on the chosen sqrt(2).
    lo,hi=Q(7,5),Q(3,2)
    assert lo>0 and lo**2<2<hi**2
    assert -1<0<Q(1,4)<Q(4,5)-hi/10<Q(4,5)-lo/10
    assert Q(4,5)-lo/10<Q(4,5)+lo/10<Q(4,5)+hi/10<1<2
    assert sum((x==Z for x in X),0)==1
    return locals()

def census(d):
    X,h,f,rows=d["X"],d["h"],d["f"],d["rows"]
    @lru_cache
    def size(T):return 1+sum(map(size,T))
    @lru_cache
    def gam(T):return size(T)*prod(map(gam,T))
    @lru_cache
    def trees(k):
        if k==1:return ((),)
        U=[T for b in range(1,k)for T in trees(b)]
        return tuple(F for n in range(1,k)
                       for F in combinations_with_replacement(U,n)
                       if sum(map(size,F))==k-1)
    @lru_cache
    def phi(T):
        return tuple(prod((dot(a,phi(ch))for ch in T),start=O)for a in rows)
    def mul(q,p):return [a*b for a,b in zip(q,p)]
    cap={1:[],2:[],3:[],4:[h],5:[h,mul(X,h),f],
         6:[h,mul(X,h),f,mul(X,f)],
         7:[h,mul(X,h),f,mul(X,f),mul(X,mul(X,f))]}
    # Exact vector-rank computation in the number field (zero rows allowed).
    def rank(vs):
        A=[list(r)for r in vs]; i=0
        for j in range(7):
            p=next((k for k in range(i,len(A))if A[k][j]),None)
            if p is None:continue
            A[i],A[p]=A[p],A[i];piv=A[i][j]
            for k in range(i+1,len(A)):
                q=A[k][j]/piv
                if q:A[k]=[b-q*a for a,b in zip(A[i],A[k])]
            i+=1
        return i
    running=[]; total=0; grades=[]; count=[]
    for k in range(1,8):
        for T in trees(k):
            col=phi(T); res=[z-u**(k-1)/scalar(gam(T)//k)for z,u in zip(col,X)]
            assert res[0]==res[-1]==Z
            running.append(res)
            total+=1
        assert rank(cap[k])==len(cap[k])
        assert rank(running)==len(cap[k])==rank(cap[k]+running)
        grades.append(len(cap[k]));count.append(len(trees(k)))
    print("actual ordinary rooted profiles through size 7:",count,"cumulative",total)
    print("cumulative actual defect grades:",grades)
    # First quiet through input size 6, but true size-8 child's degree-six probe.
    gap=dot(rows[-1],[u**6 for u in X])-O/scalar(7)
    print("quiet row scalar child c^6 action defect:",out(gap))
    assert gap!=Z

if __name__=="__main__":
    d=fixture()
    print("separated clocks",list(map(out,d["X"])))
    print("quiet original row",list(map(out,d["rows"][-1])))
    print("genuine slope on C3",out(d["Hslope"]))
    print("true cubic heights",out(d["ha"]),out(d["hb"]),"and new f ingress",out(d["fr"]))
    print("q on off sites",list(map(out,d["q"])))
    census(d)
