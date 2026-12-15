#!/usr/bin/env python3
"""Close the both-distinguished-endpoint nonzero-mean singleton slice."""
from pathlib import Path
from runpy import run_path
assert __debug__
base=Path(__file__).resolve().parent
prior=run_path(str(base/"sdirk16-nonsparse-one-fresh.py"))
Ball,one,zero,add,scale,mul,peval,hull,M,mu,RT,VT,sep,through,cover,margin,endpoint_fibers,roots2=[
    prior[k]for k in ("Ball","one","zero","add","scale","mul","peval","hull","M","mu","RT",
                        "VT","sep","through","cover","margin","endpoint_fibers","roots2")]

def divQ(K,r,s):
    q=hull([r,s])
    K=K[:]
    out=[zero]*max(1,len(K)-2)
    for j in range(len(K)-3,-1,-1):
        out[j]=K[j+2]
        for k,c in enumerate(q):K[j+k]-=c*out[j]
    return out
def Krows(Q):return [[one],[zero,one],Q,[zero]+Q]
def bothold(fibers):
    old,_=fibers
    for b,T in old:
        tau=b if T is one else one
        R=RT(T); P=RT(tau); V=VT(T)
        P=add(P,scale(V,-peval(P,T)/sep(peval(V,T))))
        yield b,T,tau,sep(peval(R,T)),sep(peval(P,tau))
def rows_W(b,r,s,Rr,Rs,W2,y,z):
    Q=hull([r,s])
    W=mul(Q,W2)
    A0=M(W); A1=M([zero]+W)
    Dy=A1-z*A0

    s_h=mul([-s,one],W2); r_h=mul([-r,one],W2)
    Mr0=M(s_h)-peval(s_h,r)/Rr
    Mr1=M([zero]+s_h)-r*peval(s_h,r)/Rr
    Ms0=M(r_h)-peval(r_h,s)/Rs
    Ms1=M([zero]+r_h)-s*peval(r_h,s)/Rs

    def Psi(K):
        H=divQ(K,r,s)
        return (Dy*peval(H,y)+peval(K,r)*(Mr1-z*Mr0)/(r-s)
                +peval(K,s)*(Ms1-z*Ms0)/(s-r))
    def Xi(K):
        H=divQ(K,r,s)
        H=H+[zero]*(3-len(H))
        return (A1*(H[1]+H[2]*(y+z))+A0*(H[0]-H[2]*y*z)
                +peval(K,r)*Mr0/(r-s)+peval(K,s)*Ms0/(s-r))
    return [Dy]+[Psi(K)for K in Krows(Q)]+[Xi(mu(K))for K in Krows(Q)]

def det2(A,B,C,D):return add(mul(A,D),scale(mul(B,C),-1))
def sample(t,ypos,a,b,r,s,Rr,Rs,W2):
    y,z=(a,t)if ypos else(t,a)
    return rows_W(b,r,s,Rr,Rs,W2,y,z)
def pencil(a,b,r,s,Rr,Rs,ypos):
    B3=hull([one,a,b])
    m=[M([zero]*j+B3) for j in range(4)]
    mom=[[m[j+1],-m[j]]for j in range(3)]
    L=[]
    A=[]
    for i in range(3):
        P=[zero]*i+[one]
        z0=sample(zero,ypos,a,b,r,s,Rr,Rs,P)
        z1=sample(one,ypos,a,b,r,s,Rr,Rs,P)
        c=[ [v,w-v]for v,w in zip(z0,z1) ]
        A.append(c)
        y=[a]if ypos else [zero,one]
        L.append(through(add(c[8],scale(mul(y,c[7]),-1)),2))
    if ypos:
        L=[through(add(p,scale(q,one/4)),1)for p,q in zip(L,mom)]
    v0,v1,v2=mom
    l0,l1,l2=L
    d=det2(v0,v1,l0,l1)
    hn=det2(v0,v2,l0,l2)
    pn=det2(v1,v2,l1,l2)
    p=[pn,scale(hn,-1),d]
    rows=[add(*(mul(f,coeff[i]) for f,coeff in zip(p,A)))for i in range(9)]
    Dy,Py1,PyX,PyQ,PyXQ,Xi1,XiX,XiQ,XiXQ=rows
    N1=det2(Dy,Py1,XiQ,Xi1)
    N2=det2(Dy,PyX,XiQ,XiX)
    return d,hn,pn,through(N1,4),through(N2,4)


def early_a(fibers):
    nden,nrow=0,0
    lo_den,lo_row=None,None
    for b,T,tau,Rr,Rs in bothold(fibers):
        for a in roots2:
            for a_first in (True,False):
                d,h,p,P,Q=pencil(a,b,T,tau,Rr,Rs,a_first)
                for t in cover(d,105):
                    m=max(margin(peval(h,t)),margin(peval(p,t)))
                    assert m>0
                    lo_den=m if lo_den is None else min(lo_den,m)
                    nden+=1
                for t in cover(P,105):
                    m=margin(peval(Q,t))
                    assert m>0
                    lo_row=m if lo_row is None else min(lo_row,m)
                    nrow+=1
    assert (nden,nrow)==(22,50)
    print("Both distinguished endpoints, old a first or second:",
          nden,"singular-clock cuts,",nrow,"regular-clock cuts.")
    print("Certified powers-of-two lower bounds:",
          lo_den.bit_length()-1-Ball.bits,lo_row.bit_length()-1-Ball.bits)


def late_polynomials(a,r,s,Rr,Rs):
    def coefficients(W2):
        Q=hull([r,s])
        W=mul(Q,W2)
        A0=M(W); A1=M([zero]+W)
        sh=mul([-s,one],W2); rh=mul([-r,one],W2)
        Mr0=M(sh)-peval(sh,r)/Rr
        Mr1=M([zero]+sh)-r*peval(sh,r)/Rr
        Ms0=M(rh)-peval(rh,s)/Rs
        Ms1=M([zero]+rh)-s*peval(rh,s)/Rs
        def xi(K):
            # Its Q-quotient is affine, so this row does not use y or z.
            H=divQ(K,r,s)
            return (A1*(H[1] if len(H)>1 else zero)+A0*H[0]
                    +peval(K,r)*Mr0/(r-s)+peval(K,s)*Ms0/(s-r))
        return [A0,A1,Mr0/(r-s)+Ms0/(s-r),
                Mr1/(r-s)+Ms1/(s-r),r*Mr0/(r-s)+s*Ms0/(s-r),
                r*Mr1/(r-s)+s*Ms1/(s-r),xi(mu([one])),
                xi(mu([zero,one])),xi(mu(Q))]
    p=[-a,one]
    coefficients0=coefficients([zero]+p)
    coefficients1=coefficients(scale(p,-1))
    A0,A1,v1,u1,vx,ux,f,g,c=[[z,t]for z,t in zip(coefficients0,coefficients1)]
    U1=det2(A1,c,u1,f)
    Ux=det2(A1,c,ux,g)
    V1=det2(A0,c,v1,f)
    Vx=det2(A0,c,vx,g)
    P=add(mul(A1,det2(g,f,vx,v1)),mul(A0,det2(f,g,u1,ux)),mul(c,det2(u1,ux,v1,vx)))
    assert len(P)==4
    return P,U1,Ux,V1,Vx

def late_a(fibers):
    nroot=nchecked=0
    low=None
    for b,T,tau,Rr,Rs in bothold(fibers):
        for a in roots2:
            P,U1,Ux,V1,Vx=late_polynomials(a,T,tau,Rr,Rs)
            for w in cover(P,104):
                nroot+=1
                a0,a1,b0,b1=[peval(f,w)for f in (U1,Ux,V1,Vx)]
                piv=[(p,q)for p,q in ((a0,b0),(a1,b1))if not q.contains0()]
                assert piv
                p,q=max(piv,key=lambda v:margin(v[1]))
                z=p/q
                if not ((a0-z*b0).contains0() and (a1-z*b1).contains0()):continue
                fixed=[one,b,a,w,z]
                for i,x in enumerate(fixed):
                    for t in fixed[:i]:sep(x-t)
                B5=hull(fixed)
                y=M([zero]+B5)/sep(M(B5))
                for x in fixed:sep(x-y)
                row=rows_W(b,T,tau,Rr,Rs,hull([a,w]),y,z)
                m=margin(row[8]-y*row[7])
                assert m>0
                low=m if low is None else min(low,m)
                nchecked+=1
    assert (nroot,nchecked)==(36,36)
    print("Both distinguished endpoints, old a third or fourth:",
          nroot,"cubic boxes and",nchecked,"strict tap-free cuts.")
    print("Certified power-of-two lower bound:",low.bit_length()-1-Ball.bits)

if __name__=="__main__":
    fibers=endpoint_fibers()
    early_a(fibers)
    late_a(fibers)
    print("Both-distinguished-endpoint piece closed.")
