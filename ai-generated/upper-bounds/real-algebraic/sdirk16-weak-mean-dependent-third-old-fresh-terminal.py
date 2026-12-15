#!/usr/bin/env python3
"""Proportional third-old chart with a genuinely fresh terminal."""
from math import factorial, isqrt
from json import loads
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError('Run the exact replay with assertions enabled.')
base=Path(__file__).resolve().parent
head=run_path(str(base/"sdirk16-triple-port.py"))
head["triple"].setup()
from witness import Ball,hull,integ,peval,replay_root

import witness
Ball.bits=1024
Ball.unit=1<<Ball.bits
outer=replay_root(head["packet"]/"root.json")
data=loads((head["packet"]/"root.json").read_text())
st=1<<(Ball.bits-data["bits"])
mid=[Ball(v*st) for v in data["center"]]
pre=[[Ball(v*st)for v in row]for row in data["preconditioner"]]
for _ in range(4):
    change=witness.matvec(pre,witness.eq(*mid))
    mid=[Ball(x.lo-(u.lo+u.hi)//2) for x,u in zip(mid,change)]
rad=1<<(Ball.bits-870)
box=[Ball(x.lo-rad,x.hi+rad)for x in mid]
assert all(y.lo<x.lo<=x.hi<y.hi for x,y in zip(box,outer))
assert 2*max(v.bound() for v in witness.matvec(pre,witness.eq(*mid)))<rad
E=witness.matmul(pre,witness.jac(box))
assert 2*max(sum((a-b).bound()for a,b in zip(row,t)) for row,t in zip(E,witness.eye(7,box[0])))<Ball.unit
_,v,w,p3,gamma,_,_=box
hull_head=hull([1-gamma*x for x in (v,w,p3)])
moments=[integ(hull_head,j)/gamma**j for j in range(7)]
zero,one=Ball.fromval(0),Ball.fromval(1)
det=head["det"]

def sep(v):
    assert not v.contains0()
    return v

rows=[[moments[i+j] for j in range(5)] for i in range(3)]+[
    [moments[i+j+1]/(j+1) for j in range(5)] for i in range(2)]
den=sep(det(rows))
def solve(b):
    return [det([[b[i] if j==k else rows[i][j] for j in range(5)]
                  for i in range(5)])/den for k in range(5)]
R0,R1,R2,V0,V1=map(solve,([one,zero,zero,one,zero],[zero,one,zero,zero,one],
                        [zero,zero,one,zero,zero],[zero,zero,zero,one,zero],
                        [zero,zero,zero,zero,one]))
def RT(t):
    return [a+t*b+t*t*c for a,b,c in zip(R0,R1,R2)]
def VT(t):
    return [a+t*b for a,b in zip(V0,V1)]

def M(f):
    assert len(f)<=len(moments)
    return sum(a*b for a,b in zip(moments,f))
def JN(f):
    return [zero]+[a/(j+1) for j,a in enumerate(f)]
def cover(co, depth=73):
    sep(co[-1])
    n=len(co)-1
    out=[]
    for sign in (-1,1):
        bs=[a*factorial(i)*factorial(n-i)*sign**i for i,a in enumerate(co)]
        stack=[(bs,0,0)]
        while stack:
            row,k,h=stack.pop()
            if all(v.lo>0 for v in row) or all(v.hi<0 for v in row):continue
            if h==depth or all(v.contains0() for v in row):
                assert k+1<1<<h
                st=Ball.unit>>h
                t=Ball(k*st,(k+1)*st)
                out.append(sign*t/(one-t))
                continue
            left,right=[row[0]],[row[-1]]
            while len(row)>1:
                row=[Ball((u.lo+v.lo)//2,(u.hi+v.hi+1)//2)
                     for u,v in zip(row,row[1:])]
                left.append(row[0]);right.append(row[-1])
            stack.extend(((left,2*k,h+1),(right[::-1],2*k+1,h+1)))
    merged=[]
    for t in sorted(out,key=lambda v:v.lo):
        if merged and merged[-1].hi>=t.lo:
            merged[-1]=Ball(merged[-1].lo,max(merged[-1].hi,t.hi))
        else:merged.append(t)
    return merged

# Monic quotient in X; divisibility follows from the prescribed two old values.
def scale(A,v):
    return [v*a for a in A]
def add(*rows):
    return [sum(row[i] for row in rows if i<len(row))
            for i in range(max(map(len,rows)))]
def mul(p,q):
    out=[zero]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j]+=a*b
    return out
def transformed(K0,c0,d0,pc,pd,Q0,JQ):
    ac,ad=peval(K0,c0)/pc,peval(K0,d0)/pd
    L=[(c0*ad-d0*ac)/(c0-d0),(ac-ad)/(c0-d0)]
    rem=add(K0,mul(add(Q0,scale(JQ,-1)),L))
    ans=[zero]*3
    for j in (2,1,0):
        ans[j]=rem[j+2]
        for k,v in enumerate(Q0):
            rem[j+k]-=v*ans[j]
    assert all(v.contains0() for v in rem)
    return ans,L
def res(a,b):
    n,m=len(a)-1,len(b)-1
    return det([[zero]*i+a+[zero]*(m-i-1) for i in range(m)]+[
                      [zero]*i+b+[zero]*(n-i-1) for i in range(n)])
def eno(v):
    return head["enclose"](v,9)

def derivative(p):
    return [i*p[i] for i in range(1,len(p))]

def padded(q,n):
    assert len(q)<=n
    return q+[zero]*(n-len(q))

k=isqrt(2*Ball.unit**2)
assert k*k<2*Ball.unit**2<(k+1)*(k+1)
root2=Ball(k,k+1)
pairs=((2-root2,2+root2),(2-root2,3-2*root2),(2+root2,3+2*root2))

# Bivariate polynomials are lists in T of lists in the first clock y.
def ba(*ps):
    return [add(*(p[j]for p in ps if j<len(p)))for j in range(max(map(len,ps)))]
def bs(p,k):
    return [scale(f,k)for f in p]
def bm(p,q):
    out=[[zero]for _ in range(len(p)+len(q)-1)]
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j]=add(out[i+j],mul(a,b))
    return out
def nest(f):
    return [[x] for x in f]
def transpose(p):
    return [list(t)for t in zip(*p)]
def eval_x(p,x):
    return add(*(scale(row,x**j) for j,row in enumerate(p)))
def res22(F,G):
    a,b,c=F;d,e,f=G
    A=add(mul(c,d),scale(mul(a,f),-1))
    B=add(mul(c,e),scale(mul(b,f),-1))
    C=add(mul(b,d),scale(mul(a,e),-1))
    return add(mul(A,A),scale(mul(B,C),-1))

def tr_rows(c,d,Q,JQ,pc,pd):
    rr,ll=zip(*(transformed(R,c,d,pc,pd,Q,JQ) for R in (R0,R1,R2)))
    return transpose(rr),transpose(ll)

cuts=[]
def pen_need(y,z,c,d,T,eta,f,b,Q,JQ,pc,pd,taus):
    """Either two-model determinant is a necessary zero."""
    fy=peval(f,y)
    a=1+(1+eta)*fy
    b0=c-2-peval(b,c)+eta*(y-peval(b,c))
    model_t=RT(T)
    r0,_=transformed(model_t,c,d,pc,pd,Q,JQ)
    ry=peval(r0,y)
    rc=peval(model_t,c)
    def vals(K):
        rk,lk=transformed(K,c,d,pc,pd,Q,JQ)
        sk=peval(K,c)
        ky=peval(rk,y)
        E=a*sk/pc+b0*ky
        Ealt=rc*ky-ry*sk
        F=rk[2]*(z+y)+rk[1]+eta*(peval(lk,z)+(z-y-2)*ky)
        return E,Ealt,F
    ev,ealt,fv=vals(VT(T))
    for tau in taus:
        et,e2,ft=vals(RT(tau))
        tests=(et*fv-ev*ft,e2*fv-ealt*ft)
        guard=max(0 if g.contains0() else min(abs(g.lo),abs(g.hi)) for g in tests)
        assert guard>0,("unresolved penultimate gate",*[eno(t)for t in (y,z,c,d,T,tau)])
        cuts.append(guard)

def extra_clock(y,z,c,d,T):
    b5=hull([y,z,c,d,T])
    return M([zero]+b5)/sep(M(b5))

def split_q(r,l,y,beta,f,c):
    ry,ly=eval_x(r,y),eval_x(l,y)
    fy=peval(f,y)
    u=eval_x(l,c)
    a0=add(scale(u,1+fy),scale(ry,c-2-peval(beta,c)))
    a1=add(scale(u,fy),scale(ry,y-peval(beta,c)))
    A=add(scale(a0,-(beta[1]+fy)),scale(a1,f[2]))
    B=add(scale(a0,-(y-peval(beta,y)+2*fy)),scale(a1,-peval(derivative(f),y)))
    C=add(mul(a1,r[2]),scale(mul(a0,add(l[1],ry)),-1))
    D=add(scale(mul(a1,add(r[1],scale(r[2],2*y))),-1),mul(a0,add(ly,scale(ry,-2))))
    return a0,a1,A,B,C,D

def anchored(c,d,Q,JQ,pc,pd,beta,f,r,l,balanced):
    y=one
    a0,a1,A,B,C,D=split_q(r,l,y,beta,f,c)
    sep(res(a0,a1))
    P=add(mul(A,D),scale(mul(B,C),-1))
    assert len(P)==7
    first=0
    for T in cover(P,89):
        eta=-peval(a0,T)/sep(peval(a1,T))
        aa,bb,cc,dd=[peval(k,T)for k in (A,B,C,D)]
        s=bb/aa if not aa.contains0() else dd/sep(cc)
        if not (aa*s-bb).contains0() or not (cc*s-dd).contains0():
            continue
        z=y+s
        pen_need(y,z,c,d,T,eta,f,beta,Q,JQ,pc,pd,(d,extra_clock(y,z,c,d,T)))
        first+=1

    Dt=add([-peval(beta,one),one],mul([one,one],f))
    E=[f[1]+f[2],f[2]]
    u=eval_x(l,c)
    a0=ba(bm(nest(u),[add([one],f)]),bs(transpose(r),c-2-peval(beta,c)))
    a1=ba(bm(nest(u),[f]),bm(transpose(r),[[-peval(beta,c),one]]))
    Z=ba(bm(ba(nest(r[1]),bm(nest(r[2]),[[one,one]])),[Dt]),
         bm(ba(nest(eval_x(l,one)),bs(bm(transpose(r),[[one,one]]),-1)),[E]))
    assert all(all(v.contains0() for v in q[3:]) for q in Z)
    Z=[q[:3] for q in Z]  # exact y^4 and y^3 cancellations
    C=ba(bm(a0,[Dt]),bm(a1,[E]))
    if balanced:
        Z=ba(nest(r[1]),bm(nest(r[2]),[[one,one]]))
        C=nest(add(scale(u,3*one/4),scale(eval_x(r,one),c-2-peval(beta,c))))
    P=res22(Z,C)
    assert len(P)==(3 if balanced else 15)
    second=0
    for y in cover(P,89):
        eta=zero if balanced else peval(E,y)/sep(peval(Dt,y))
        z=one
        zq,cq=[[peval(p,y) for p in arr]for arr in (Z,C)]
        q=zq if not zq[-1].contains0() else cq
        for T in cover(q,86):
            if not(peval(zq,T).contains0() and peval(cq,T).contains0()):
                continue
            pen_need(y,z,c,d,T,eta,f,beta,Q,JQ,pc,pd,(d,extra_clock(y,z,c,d,T)))
            second+=1
    return first,second

def balanced_fresh(c,d,Q,JQ,pc,pd,beta,f,r,l):
    old=eval_x(l,c)
    xi=sep(c-2-peval(beta,c))
    D=mul(Q,[-one,one])
    ms=[M([zero]*i+D)for i in range(4)]
    shifted=[add(r[0],scale(old,3/(4*xi))),r[1],r[2]]
    S=add(*(add(scale(k,ms[i+1]),[zero]+scale(k,-ms[i]))for i,k in enumerate(shifted)))
    assert len(S)==4
    eta_zero=0
    for T in cover(S,95):
        yz_poly=[peval(k,T)for k in shifted]
        yz=cover(yz_poly,88)
        for X0 in yz:
            sep(peval(derivative(yz_poly),X0))
        if not yz:
            continue
        assert len(yz)==2
        for y,z in (yz,yz[::-1]):
            pen_need(y,z,c,d,T,zero,f,beta,Q,JQ,pc,pd,(d,one))
            eta_zero+=1
    # The other factor of the first-two identity gives z=(3y-1)/2.
    yz_sum=[-one/2,5*one/2]
    yz_prod=[zero,-one/2,3*one/2]
    den=add([ms[2]],scale(yz_sum,-ms[1]),scale(yz_prod,ms[0]))
    num=add([ms[3]],scale(yz_sum,-ms[2]),scale(yz_prod,ms[1]))
    B2=mul(den,den);AB=mul(den,num);A2=mul(num,num)
    def at_T(q):
        return add(scale(B2,q[0]),scale(AB,q[1]),scale(A2,q[2]))
    rt=[at_T(q)for q in r];lt=[at_T(q)for q in l]
    u=add(lt[0],scale(lt[1],c))
    ry=add(rt[0],[zero]+rt[1],[zero,zero]+rt[2])
    m0=add(scale(u,3*one/4),scale(ry,xi))
    m1=add(scale(u,-one/4),mul(ry,[-peval(beta,c),one]))
    w0=add(rt[1],mul(rt[2],yz_sum))
    w1=add(lt[0],mul(lt[1],[-one/2,3*one/2]),mul(ry,[-5*one/2,one/2]))
    pr=add(mul(m1,w0),scale(mul(m0,w1),-1))
    assert len(pr)==14
    D_zero=0
    for y in cover(pr,95):
        T=peval(num,y)/sep(peval(den,y))
        z=(3*y-1)/2
        a0,a1=peval(m0,y),peval(m1,y)
        b0,b1=peval(w0,y),peval(w1,y)
        eta=-a0/a1 if not a1.contains0() else -b0/sep(b1)
        if not (a0+a1*eta).contains0() or not (b0+b1*eta).contains0():
            continue
        pen_need(y,z,c,d,T,eta,f,beta,Q,JQ,pc,pd,(d,one))
        D_zero+=1
    return eta_zero,D_zero

def dpivot(rows):
    A=[r[:] for r in rows]
    ans=one;n=len(A)
    for j in range(n):
        fol=max(range(j,n),key=lambda i:0 if A[i][j].contains0() else min(abs(A[i][j].lo),abs(A[i][j].hi)))
        if A[fol][j].contains0():
            m=ans.bound()
            for row in A[j:]:
                m=-((-m*sum(v.bound()for v in row[j:]))//Ball.unit)
            return Ball(-m,m)
        if fol!=j:
            ans=-ans;A[j],A[fol]=A[fol],A[j]
        pivot=A[j][j]
        ans*=pivot
        for i in range(j+1,n):
            if not A[i][j].bound():continue
            k=A[i][j]/pivot
            for l in range(j+1,n):
                A[i][l]-=k*A[j][l]
    return ans

def result(a,b):
    n,m=len(a)-1,len(b)-1
    return dpivot([[zero]*j+a+[zero]*(m-j-1)for j in range(m)]+[
                    [zero]*j+b+[zero]*(n-j-1)for j in range(n)])

def interp(vals,start):
    out=[zero]*len(vals)
    basis=[one]
    for i in range(len(vals)):
        w=vals[0]/factorial(i)
        for j,a in enumerate(basis):
            out[j]+=w*a
        basis=mul(basis,[-(start+i),one])
        vals=[b-a for a,b in zip(vals,vals[1:])]
    return out

def unbalanced_fresh(c,d,Q,JQ,pc,pd,beta,f,r,l):
    rr=transpose(r)
    D0=mul(Q,[-one,one])
    ms=[M([zero]*i+D0)for i in range(4)]
    m0,m1,m2,m3=ms
    b=[ [m2,-m1],[-m1,m0] ]
    a=[ [m3,-m2],[-m2,m1] ]
    sig=ba(a,bs(bm(b,[[zero,one]]),-1))
    j0=ba(bs(sig,f[2]),bm(b,[derivative(f)]))
    j1=ba(bm(sig,[add([beta[1]],f)]),
          bs(bm(b,[add([zero,one],scale(beta,-1),scale(f,2))]),-1))
    k0=ba(bm(sig,nest(r[2])),bm(b,transpose([scale(r[j],j)for j in range(1,len(r))])))
    k1=ba(bm(sig,ba(nest(l[1]),rr)),
          bm(b,ba(transpose(l),bs(rr,-2))))
    u=eval_x(l,c)
    bc=peval(beta,c)
    a0=ba(bm(nest(u),[add([one],f)]),bs(rr,c-2-bc))
    a1=ba(bm(nest(u),[f]),bm(rr,[[-bc,one]]))
    H=ba(bm(j0,k1),bs(bm(k0,j1),-1))
    P=ba(bm(j0,a1),bs(bm(a0,j1),-1))
    assert len(P)==4 and len(H)==5 and all(len(q)<=7 for q in P)
    assert all(v.contains0() for q in H for v in q[5:])
    H=[q[:5]for q in H]  # two leading coefficients vanish by the degree argument

    dm=sep(m0*m2-m1*m1)
    S=(m0*m3-m1*m2)/dm
    N=(m1*m3-m2*m2)/dm
    pole=[N,-S,one]
    assert (S*S-4*N).lo>0
    qy=cover(pole,150)
    assert len(qy)==2
    for root_box in qy:
        sep(peval(derivative(pole),root_box))
    for yp,tp in (qy,qy[::-1]):
        av=-m2+m1*yp
        bv=sep(-m1+m0*yp)
        sv=av-yp*bv
        a0p=[peval(w,yp)for w in a0];a1p=[peval(w,yp)for w in a1]
        J0=f[2]*sv+bv*peval(derivative(f),yp)
        J1=(beta[1]+peval(f,yp))*sv-bv*(yp-peval(beta,yp)+2*peval(f,yp))
        ry,ly=eval_x(r,yp),eval_x(l,yp)
        K0=add(scale(r[2],sv),scale(eval_x([scale(r[i],i)for i in (1,2)],yp),bv))
        K1=add(scale(add(l[1],ry),sv),scale(add(ly,scale(ry,-2)),bv))
        P1=add(scale(a1p,J0),scale(a0p,-J1))
        H1=add(scale(K1,J0),scale(K0,-J1))
        sep(peval(P1,tp))
        sep(res(P1,H1))

    tstar=m1/sep(m0)
    alpha=add(scale(u,f[2]),scale(r[2],c-2-bc))
    sep(alpha[-1]);sep(peval(alpha,tstar));sep(f[2])
    def proj(y):
        py,hy=[[peval(v,y)for v in q]for q in (P,H)]
        return result(py,hy)/sep(peval(pole,y))**2
    start=-one*29/2
    co=interp([proj(start+i) for i in range(31)],start)
    assert (peval(co,one*39/2)-proj(one*39/2)).contains0()
    Ys=cover(co,115)
    nT=ng=0
    for y in Ys:
        py,hy=[[peval(v,y)for v in q]for q in (P,H)]
        q=py if not py[-1].contains0() else hy
        for T in cover(q,98):
            if not (peval(py,T).contains0() and peval(hy,T).contains0()):
                continue
            nT+=1
            by,ay=[peval([peval(w,y)for w in v],T)for v in (b,a)]
            z=ay/sep(by)
            coeffs=[[peval([peval(w,y)for w in v],T)for v in g]for g in ((a0,a1),(j0,j1),(k0,k1))]
            available=[p for p in coeffs if not p[1].contains0()]
            assert available
            e0,e1=available[0]
            eta=-e0/e1
            if any(not (w+t*eta).contains0() for w,t in coeffs):
                continue
            ng+=1
            pen_need(y,z,c,d,T,eta,f,beta,Q,JQ,pc,pd,(d,one))
    return len(Ys),nT,ng

anchored_counts=[];balanced_counts=[];unbalanced_counts=[]
for is_balanced,pair in zip((True,False,False),pairs):
    for c,d in (pair,pair[::-1]):
        Q=hull([c,d]);JQ=JN(Q)
        pc,pd=map(sep,(peval(JQ,c),peval(JQ,d)))
        g,beta=transformed(JN([zero]+Q),c,d,pc,pd,Q,JQ)
        f=add(g,[zero,-one])
        if is_balanced:
            assert all((x-y).contains0()for x,y in zip(f,(-one/4,zero,zero)))
            assert all((x-y).contains0()for x,y in zip(beta,(-one/4,3*one/4)))
        r,l=tr_rows(c,d,Q,JQ,pc,pd)
        anchored_counts.append(anchored(c,d,Q,JQ,pc,pd,beta,f,r,l,is_balanced))
        if is_balanced:
            balanced_counts.append(balanced_fresh(c,d,Q,JQ,pc,pd,beta,f,r,l))
        else:
            unbalanced_counts.append(unbalanced_fresh(c,d,Q,JQ,pc,pd,beta,f,r,l))
assert anchored_counts==[(2,2),(6,2),(2,14),(2,10),(6,8),(6,4)]
assert balanced_counts==[(6,5),(6,9)]
assert unbalanced_counts==[(16,16,13),(18,18,15),(20,20,17),(20,20,17)]
assert len(cuts)==304 and min(cuts)>=4*Ball.unit
print("Anchored first/second live 1:",anchored_counts,flush=True)
print("Both first two fresh, balanced eta=0/D=0:",balanced_counts,flush=True)
print("Both first two fresh, unbalanced projected/lifted/compatible:",unbalanced_counts,flush=True)
print("Strict penultimate cuts:",len(cuts),"minimum dyadic lower exponent:",min(cuts).bit_length()-1-Ball.bits)
