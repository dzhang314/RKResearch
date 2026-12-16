#!/usr/bin/env python3
"""Complete the generic affine old-pair chart for second labels a and b."""
from pathlib import Path
from runpy import run_path
from math import factorial, isqrt

assert __debug__
base=Path(__file__).resolve().parent

from math import factorial
def fsign(v):
    return 1 if v.lo>0 else (-1 if v.hi<0 else 0)
def quick_cover(co,depth=82):
    sep(co[-1])
    n=len(co)-1
    out=[]
    for sgn in (-1,1):
        bs=[a*factorial(i)*factorial(n-i)*sgn**i for i,a in enumerate(co)]
        stack=[(bs,0,0)]
        def xfrom(t):
            q=Ball(t)
            return sgn*q/(one-q)
        while stack:
            row,k,h=stack.pop()
            signs=list(map(fsign,row))
            if all(v==1 for v in signs)or all(v==-1 for v in signs):continue
            if 0 not in signs and sum(a!=b for a,b in zip(signs,signs[1:]))==1:
                st=Ball.unit>>h
                lo,hi=k*st,(k+1)*st
                left=signs[0];target=Ball.unit>>depth
                success=True
                while hi==Ball.unit or hi-lo>target:
                    step=hi-lo
                    probes=[lo+step//2,lo+step//4,hi-step//4]
                    found=False
                    for t in probes:
                        if not (lo<t<hi) or t==Ball.unit:continue
                        ss=fsign(peval(co,xfrom(t)))
                        if ss:
                            if ss==left:lo=t
                            else:hi=t
                            found=True;break
                    if not found:
                        success=False;break
                if success:
                    t=Ball(lo,hi)
                    out.append(sgn*t/(one-t))
                    continue
            if h==depth or all(v==0 for v in signs):
                assert k+1<1<<h
                st=Ball.unit>>h
                t=Ball(k*st,(k+1)*st)
                out.append(sgn*t/(one-t))
                continue
            left,right=[row[0]],[row[-1]]
            while len(row)>1:
                row=[Ball((u.lo+v.lo)//2,(u.hi+v.hi+1)//2)for u,v in zip(row,row[1:])]
                left.append(row[0]);right.append(row[-1])
            stack.extend(((left,2*k,h+1),(right[::-1],2*k+1,h+1)))
    merged=[]
    for t in sorted(out,key=lambda u:u.lo):
        if merged and merged[-1].hi>=t.lo:
            merged[-1]=Ball(merged[-1].lo,max(merged[-1].hi,t.hi))
        else:merged.append(t)
    return merged

def cut_cubic(co, depth=75):
    if len(co)!=4:
        return quick_cover(co,depth)
    ell=fsign(co[-1])
    if not ell:
        return quick_cover(co,depth)
    P=co if ell==1 else scale(co,-1)
    b=max((v/P[-1]).bound()for v in P[:-1])
    R=Ball.unit*(2+(b+Ball.unit-1)//Ball.unit)
    delta=P[2]*P[2]-3*P[1]*P[3]
    C=[-R,R]
    signs=[-1,1]
    if delta.lo>0:
        q=Ball(isqrt(delta.lo*Ball.unit),isqrt(delta.hi*Ball.unit)+1)
        critical=[(-P[2]-q)/(3*P[3]),(-P[2]+q)/(3*P[3])]
        cp=[fsign(peval(P,v))for v in critical]
        if 0 in cp or critical[0].hi>=critical[1].lo:
            return quick_cover(co,depth)
        C=[-R]+[(v.lo+v.hi)//2 for v in critical]+[R]
        if not all(a<b for a,b in zip(C,C[1:])):
            return quick_cover(co,depth)
        signs=[-1]+cp+[1]
    elif delta.hi>=0:
        return quick_cover(co,depth)
    ans=[]
    for l,h,sl,sh in zip(C,C[1:],signs,signs[1:]):
        if sl==sh:continue
        while h-l>Ball.unit>>depth:
            step=h-l
            ok=False
            for t in (l+step//2,l+step//4,h-step//4):
                ss=fsign(peval(P,Ball(t)))
                if ss!=0:
                    if ss==sl:l=t
                    else:h=t
                    ok=True;break
            if not ok:break
        ans.append(Ball(l,h))
    return ans

def cp(v):return [Ball.fromval(i)for i in v]
def ev(A,x):
    out=[zero]
    for c in A[::-1]:
        out=add(mul(out,x),c)
    return out
def ep(A,x):return ev([[v]for v in A],x)
def mP(A,j):return add(*(scale(u,moments[i+j])for i,u in enumerate(A)))
def dP(A,j):return add(*(scale(u,moments[i+j+1]/(i+1)-moments[i+j])for i,u in enumerate(A)))
def xmul(A,B):
    out=[[zero]for i in range(len(A)+len(B)-1)]
    for i,u in enumerate(A):
        for j,v in enumerate(B):
            out[i+j]=add(out[i+j],mul(u,v))
    return out
def xhull(O):
    out=[[one]]
    for x in O:out=xmul(out,[scale(x,-1),[one]])
    return out
def Wprod(A,B):
    if not A or not B:return []
    out=[[zero]for i in range(len(A)+len(B)-1)]
    for i,u in enumerate(A):
        for j,v in enumerate(B):
            out[i+j]=add(out[i+j],mul(u,v))
    return out
def Wsum(A,B,sgn=1):
    return [add(A[i]if i<len(A)else[zero],scale(B[i],sgn)if i<len(B)else[zero])
           for i in range(max(len(A),len(B)))]
def model_data(zidx):
    O=[cp([1]),cp([0,1]),cp([-1,2])]
    z=O[zidx]
    Q=xhull(O)
    D=cp([-2,10,-7,1]);N=cp([-5,3])
    NK=xmul([D],[[Ball.fromval(c)]for c in (-2,4,-1)])
    NQ=xmul([scale(N,-2)],xhull(O[:2]))
    NK=[add(v,w)for v,w in zip(NK,NQ)]
    JNK=[[zero]]+[scale(c,one/(i+1))for i,c in enumerate(NK)]
    JXNK=[[zero],[zero]]+[scale(c,one/(i+2))for i,c in enumerate(NK)]
    JQ=[[zero]]+[scale(c,one/(i+1))for i,c in enumerate(Q)]
    QX=[[zero]]+Q
    E0=[dP(QX,0),scale(dP(Q,0),-1)]
    E1=[dP(QX,1),scale(dP(Q,1),-1)]
    C=[cp([-12,90,-191,148,-46,5]),cp([6,-34,62,-42,11,-1])]
    Gamma=mul(mul(cp([-3,1]),mul(cp([-2,1]),cp([-2,1]))),mul(cp([-1,1]),mul(cp([-1,1]),cp([-1,1]))))
    Rr=[]
    for i,x in enumerate(O):
        Rr.append(Wsum(Wsum(Wprod(Wprod(E0,E0),[ep(R0,x)]),
                      Wprod(Wprod(E0,E1),[ep(R1,x)])),
                      Wprod(Wprod(E1,E1),[ep(R2,x)])))

    H=[cp(h) for h in HC[zidx]]
    Lr=[]
    for i,x in enumerate(O):
        v=add(ev(JXNK,x),scale(mul(z,ev(JNK,x)),-1),scale(mul(add(x,scale(z,-1)),ev(NK,x)),-1))
        tq=scale(mul(Gamma,ev(JQ,x)),2)
        Lr.append(Wsum(Wprod(C,[v]),[mul(z,tq),scale(tq,-1)]))
    ans=[]
    for j in (0,1,2):
        if j==zidx:continue
        F=Wsum(Wprod(Lr[j],Rr[zidx]),Wprod(Lr[zidx],Rr[j]),-1)
        ans.append((j,F))
    return H,ans


DEG={(1,0):81,(1,2):90,(2,0):72,(2,1):81}
EXPECTED={(1,0):(32,92,11),(1,2):(39,117,14),(2,0):(27,79,6),(2,1):(34,102,5)}
P5=[-6,45,-90,60,-14,1]
P3=[-9,23,-14,2]
SAT={1:[([-1,1],6),([-2,1],3),([-3,1],1),(P5,1)],
     2:[([-1,1],6),([-2,1],2),([-3,1],1),([-2,10,-7,1],3),(P3,1)]}
HC={1:[[-144,936,120,-10524,27054,-31564,20249,-7516,1595,-178,8],
       [792,-8088,29244,-51660,50092,-28024,9114,-1670,158,-6],
       [60,-276,-456,3135,-4650,3096,-1023,159,-9],
       [-60,516,-1413,1725,-1070,344,-53,3]],
    2:[[-288,2190,-6277,8735,-6334,2408,-448,32],
       [-714,3124,-4900,3384,-1022,104],
       [15,-244,656,-599,214,-24],
       [45,-142,139,-52,6]]}
C0=[-12,90,-191,148,-46,5]
C1=[6,-34,62,-42,11,-1]

def integer_guards(common):
    imul,isum,ipow,divisible=(common[k] for k in ("imul","isum","ipow","divisible"))
    for zi,z,P,e in ((1,[0,1],P5,3),(2,[-1,2],P3,2)):
        H=HC[zi]
        h0=isum(*(imul(imul(h,ipow([-x for x in C0],i)),ipow(C1,3-i))
                  for i,h in enumerate(H)))
        Q=imul(imul(ipow([-1,1],3),ipow([-2,1],e)),[-3,1])
        assert all(sum(v*a**j for j,v in enumerate(C1))!=0 for a in (1,2,3))
        assert divisible(h0,Q)
        assert divisible(isum(*(imul(h,ipow(z,i)) for i,h in enumerate(H))),P)
        assert divisible(isum(C0,imul(C1,z)),P)

def refine_head(pr,*,radius_bits=650,rounds=7):
    eq,jac,matvec,matmul,eye=(pr[k] for k in ("eq","jac","matvec","matmul","eye"))
    center=list(pr["mid"])
    pre=pr["pre"]
    for _ in range(rounds):
        nxt=[a-b for a,b in zip(center,matvec(pre,eq(*center)))]
        center=[Ball((u.lo+u.hi)//2) for u in nxt]
    rad=1<<(Ball.bits-radius_bits)
    box=[Ball(v.lo-rad,v.hi+rad) for v in center]
    assert all(u.lo<v.lo<=v.hi<u.hi for u,v in zip(pr["outer"],box))
    assert 2*max(u.bound() for u in matvec(pre,eq(*center)))<rad
    jacbox=matmul(pre,jac(box))
    ident=eye(7,center[0])
    assert 2*max(sum((u-v).bound() for u,v in zip(r,s))
                 for r,s in zip(jacbox,ident))<Ball.unit
    _,v,w,p3,gamma,_,_=box
    hull_head=hull([1-gamma*x for x in (v,w,p3)])
    return [pr["integ"](hull_head,j)/gamma**j for j in range(7)]

def model_rows(m):
    rows=[[m[i+j] for j in range(5)] for i in range(3)]+[
          [m[i+j+1]/(j+1) for j in range(5)] for i in range(2)]
    den=sep(det(rows))
    def solve(b):
        return [det([[b[i] if j==k else rows[i][j] for j in range(5)]
                         for i in range(5)])/den for k in range(5)]
    return list(map(solve,([one,zero,zero,one,zero],[zero,one,zero,zero,one],
                           [zero,zero,one,zero,zero])))

def M(P):
    return sum(x*y for x,y in zip(P,moments))

def RT(T):
    return [a+T*b+T*T*c for a,b,c in zip(R0,R1,R2)]

def project(old,w):
    Q=hull(old+[w])
    W=mu(Q)
    T=M([zero]+W)/sep(M(W))
    R=mul(Q,[-T,one])
    return T,M([zero]+R)/sep(M(R))

def reconstruction(old,K,w,T,tau,t):
    sites=old+[T,tau,w]
    for i,x in enumerate(sites):
        for y in sites[:i]:
            sep(x-y)
    R=RT(T)
    tail=hull([T,tau])
    Dw=sep(M(mul(hull(old),tail)))
    value=zero
    for i,x in enumerate(old):
        Qi=hull([y for j,y in enumerate(old) if j!=i])
        gx=sep(peval(K,x))
        kdd=K[1]+K[2]*(w+x)
        Ni=M(mul(Qi,tail))
        value+=peval(R,x)/sep(peval(Qi,x))*(Dw*(kdd-t*peval(Qi,w))/gx+Ni)
    return Dw,R,value

def run_checks():
    for zi in (1,2):
        H,ans=model_data(zi)
        for j,F in ans:
            degree=DEG[zi,j]
            A=polynomial_det(sylvester(H,F))
            assert all(x.contains0() for x in A[degree+1:])
            B=A[:degree+1]
            for q,e in SAT[zi]:
                for _ in range(e):
                    B=quotient(B,cp(q))
            count,raw_count,k=EXPECTED[zi,j]
            aa=quick_cover(B,100)
            assert len(aa)==count
            raw=0;cuts=[]
            for a in aa:
                hh=[peval(h,a) for h in H]
                ff=[peval(f,a) for f in F]
                ww=cut_cubic(hh,80)
                raw+=len(ww)
                for w in ww:
                    if not peval(ff,w).contains0():
                        continue
                    old=[one,a,2*a-1]
                    z=old[zi]
                    K,C=old_data(a)
                    gamma=sep(K[2]*(C[1]+one/3))
                    T,tau=project(old,w)
                    t=gamma/sep(peval(C,w))
                    Dw,R,U=reconstruction(old,K,w,T,tau,t)
                    cuts.append(t*Dw*peval(R,z)/sep(peval(K,z))+
                                (1+(z-w-2)*peval(C,z))*U)
            assert raw==raw_count and len(cuts)==count
            assert min(map(margin,cuts))>Ball.unit//(1<<k)
            print("Affine completion orientation",zi,j,":",count,"old boxes,",raw,"lifts,",len(cuts),"cuts.")

def verify():
    # Set precision before loading any of the Ball-valued companion arrays.
    run_path(str(base / "sdirk16-triple-port.py"))
    from witness import Ball as B
    saved=B.bits,B.unit
    try:
        B.bits=896; B.unit=1<<B.bits
        common=run_path(str(base / "sdirk16-nonsparse-affine-second-one.py"))
        p,ap=common["p"],common["ap"]
        globals().update({x:p[x] for x in
            ("Ball","one","zero","hull","peval","mul","add","scale","mu","sep","margin")})
        globals().update({x:ap[x] for x in ("old_data","polynomial_det","sylvester","quotient","det")})
        integer_guards(common)
        global moments,R0,R1,R2
        moments=refine_head(p["prior"])
        R0,R1,R2=model_rows(moments)
        run_checks()
        print("Affine generic second labels a,b: all 132 lifted frames excluded.")
    finally:
        B.bits,B.unit=saved

if __name__ == "__main__":
    verify()
