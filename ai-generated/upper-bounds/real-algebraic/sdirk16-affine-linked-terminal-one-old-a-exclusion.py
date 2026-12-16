#!/usr/bin/env python3
"""Shared exact affine zero-mask exclusions for old terminal/penultimate clocks."""
from pathlib import Path
from runpy import run_path
from sys import argv
from time import monotonic

# Roles are (terminal index, remaining old index) in the literal (1,a,b).
DEFAULT_ROLE=(0,2)
# old caps W,N,k,endpoint,compatibility,old-third,w-third; graph quotient
# degree before terminal/pole removal; outer quotient degree; Theta,K,J degrees.
SHAPES={
    (0,2):(34,39,17,16,6,37,64,40,307,4,0,0),
    (0,1):(40,45,20,19,6,40,60,52,277,4,16,20),
    (1,2):(40,45,20,17,8,42,63,51,307,6,15,20),
    (1,0):(40,46,20,18,8,40,58,51,302,6,15,20),
    (2,1):(46,51,23,20,8,45,66,63,337,6,18,23),
    (2,0):(40,46,20,18,8,40,58,51,302,6,15,20),
}
OLD_BOX_COUNTS={
    (0,2):(145,2,3,22), (0,1):(141,2,5,24,10),
    (1,2):(137,4,3,21,10), (1,0):(114,4,2,19,8),
    (2,1):(175,4,5,23,15), (2,0):(132,4,2,23,12),
}

def clocks(a,one,role):
    T,d=role
    v=(one,a,2*a-1)
    return v[T],v[3-T-d],v[d]

def setup(bits=8192):
    base=Path(__file__).resolve().parent
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    import witness
    def fastmul(self,o):
        if isinstance(o,witness.Jet):return NotImplemented
        if isinstance(o,int):
            return Ball(self.lo*o,self.hi*o) if o>=0 else Ball(self.hi*o,self.lo*o)
        if not isinstance(o,Ball):return NotImplemented
        def gt(l,h,v):
            if not v:return Ball(0)
            sh=(abs(v)&-abs(v)).bit_length()-1
            k=Ball.bits-sh
            if v<0:l,h=-h,-l;v=-v
            v>>=sh
            if k<=0:return Ball(l*v<<(-k),h*v<<(-k))
            return Ball(l*v>>k,-((-h*v)>>k))
        if o.lo==o.hi:return gt(self.lo,self.hi,o.lo)
        if self.lo==self.hi:return gt(o.lo,o.hi,self.lo)
        a,b,c,d=self.lo,self.hi,o.lo,o.hi
        if a>=0:
            if c>=0:l,h=a*c,b*d
            elif d<=0:l,h=b*c,a*d
            else:l,h=b*c,b*d
        elif b<=0:
            if c>=0:l,h=a*d,b*c
            elif d<=0:l,h=b*d,a*c
            else:l,h=a*d,a*c
        elif c>=0:l,h=a*d,b*d
        elif d<=0:l,h=b*c,a*c
        else:l,h=min(a*d,b*c),max(a*c,b*d)
        return Ball(l>>Ball.bits,-((-h)>>Ball.bits))
    def fastdiv(self,o):
        if isinstance(o,int):
            if o>0:return Ball(self.lo//o,-((-self.hi)//o))
            if o<0:return (-self)/(-o)
        return self*Ball.fromval(o).inv()
    Ball.__mul__=Ball.__rmul__=fastmul
    Ball.__truediv__=fastdiv
    Ball.bits=bits;Ball.unit=1<<bits
    prov=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
    prov["prepare"](radius_bits=(bits-950 if bits>=1600 else 650),rounds=(bits//260+4 if bits>=1600 else 7))
    u=prov["prepare"].__globals__
    h=run_path(str(base/"sdirk16-affine-masked-terminal-hankel.py"))
    return u,h["linked_data"],Ball,prov

def old_polys(a,u):
    one,add,mul,scale,sub=(u[k]for k in ("one","add","mul","scale","sub"))
    b=2*a-1;D=a**3-7*a*a+10*a-2;S2=a*a-4*a+2;E=4*a**3-24*a*a+39*a-17
    H=(a-3)*(a-2)**2*(a-1)**3;Gb=2*a**3-14*a*a+23*a-9;h=3*a-5
    x1,xa,xb=[-one,one],[-a,one],[-b,one]
    Qb=mul(x1,xa);Q=mul(Qb,xb)
    K0=[-one,2*one,-one/2]
    Kn=sub(scale(K0,2*D),scale(Qb,2*h))
    h0=Kn[2]-3*D;cs=3*S2*D
    Cn=[cs+3*S2*Kn[1]/2+S2*h0+h0,S2*Kn[2]-h0]
    return b,D,S2,E,H,Gb,h,x1,xa,xb,Qb,Q,K0,Kn,cs,Cn

def old_model(a,u,R,old):
    (peval,add,mul,scale,sub,quo)=(u[k]for k in ("peval","add","mul","scale","sub","quo"))
    b,D,S2,E,H,Gb,h,x1,xa,xb,Qb,Q,K0,Kn,cs,Cn=old
    one=u["one"]
    Fs=(a-1)**2*S2*E
    FR=add(scale(mul(xa,xb),S2*E*peval(R,one)),scale(mul(x1,xb),2*E*peval(R,a)),
           scale(Qb,-D*peval(R,b)))
    UR=quo(sub(mul(Kn,FR),scale(R,2*D*Fs)),Q)
    BR=sub(mul(Cn,UR),scale(FR,2*H))
    return BR,UR,Fs

def kernel_models(a,u,R,RP,V,role=DEFAULT_ROLE):
    one,peval,sep,scale,sub=(u[k]for k in ("one","peval","sep","scale","sub"))
    old=old_polys(a,u)
    b,D,S2,E,H,Gb=old[:6]
    d=clocks(a,one,role)[2]
    d_b=role[1]==2
    rs=peval(R,d)
    A=old_model(a,u,sub(scale(RP,rs),scale(R,peval(RP,d))),old)[0]
    B=old_model(a,u,sub(scale(V,rs),scale(R,peval(V,d))),old)[0]
    r=one/sep(D*S2*(a-1)**2*(E if d_b else one))
    if role[1]==0:
        A=scale(A,one/sep(a-one))  # Actual divided terminal model difference.
        den=H*(a-3)*(4*a*a-7*a+1)*E**2*rs**2
    elif d_b:
        den=H*(a-1)**2*Gb*rs**2
    else:
        Ga=a**5-14*a**4+60*a**3-90*a*a+45*a-6
        den=H*(a-1)**2*(a-2)*Ga*E**2*rs**2
    return scale(A,r),scale(B,r),den

def rows(a,u,R,receipts=False,include_BR=False,role=DEFAULT_ROLE):
    (one,z,peval,sep,add,mul,scale,sub,quo,M)=(
        u[k] for k in ("one","zero","peval","sep","add","mul","scale","sub","quo","M"))
    old=old_polys(a,u)
    b,D,S2,E,H,Gb,h,x1,xa,xb,Qb,Q,K0,Kn,cs,Cn=old
    T,_,d=clocks(a,one,role)
    xd=[-d,one]
    P=(mul(xa,xb),mul(x1,xb),Qb)[role[1]]
    kn_frame=role[1]!=2
    J=lambda p:[z]+[v/(i+1)for i,v in enumerate(p)]
    mu=lambda p:sub(J(p),p)
    U0=lambda p:[z]+p
    sc=lambda c,f:scale(f,c)
    # G=(X-d)(L I+P U) is the homogeneous kernel of the two
    # paid endpoint rows and the exact zero first correction.
    L=Kn if kn_frame else K0
    Gc=sc(2*H,xd) if kn_frame else [-Gb*(a-4),-Gb]
    LL=[M(p)for p in (mul(Q,L),U0(mul(Q,L)),mul(Q,P),U0(mul(Q,P)))]
    DD=[M(mul([-T,one],mu(p)))for p in (mul(xd,L),U0(mul(xd,L)),Q,U0(Q))]
    fr=[Gc,U0(Gc),Cn,U0(Cn)]
    def det3(l,v,g):
        return add(sc(l[0]*v[1]-l[1]*v[0],g[2]),sc(l[1]*v[2]-l[2]*v[1],g[0]),sc(l[2]*v[0]-l[0]*v[2],g[1]))
    def cof(i):
        js=[j for j in range(4)if i!=j]
        return sc((-1)**i,det3([LL[j]for j in js],[DD[j]for j in js],[fr[j]for j in js]))
    I,U=(cof(0),cof(1)),(cof(2),cof(3))
    def bm(f,g):
        x=[[z]for _ in range(len(f)+len(g)-1)]
        for j,v in enumerate(f):
            for k,w in enumerate(g):
                x[j+k]=add(x[j+k],mul(v,w))
        return x
    def flat(f):
        return [[v]for v in f]
    def sum_b(f,g):
        return [add(f[i]if i<len(f)else[z],g[i]if i<len(g)else[z])for i in range(max(len(f),len(g)))]
    BG=[sc(-one,v)for v in sum_b(bm(flat(Gc),I),bm(flat(Cn),U))]
    TG=[sc(-cs,q)for q in U] if kn_frame else [sc(-3*S2,add(sc(h,p),sc(D,q)))for p,q in zip(I,U)]
    BR,UR,Fs=old_model(a,u,R,old)
    p0=2*(a-2)*(a-1)*(2*a-3);p1=-2*(a+1)*h
    p=[p0,p1,h];ux0=p0;ux1=-6*(a-1)*(2*a*a-10*a+11)
    a0=([p1],[BR[1]],BG[1]);a1=([h],[BR[2]],BG[2])
    b0=([ux0+2*ux1,4*E+ux1],[cs*(UR[0]+2*UR[1]),cs*UR[1]],add(TG[0],mul([2*one,one],TG[1])))
    b1=(add([ux1],p),add([cs*UR[1]],BR),TG[1])
    cols=(a0,a1,b0,b1)
    def det(ms):
        (a,b,c),(d,e,f),(g,h,i)=ms
        return add(mul(a,sub(mul(e,i),mul(f,h))),mul(b,sub(mul(f,g),mul(d,i))),mul(c,sub(mul(d,h),mul(e,g))))
    def fit(f,n):
        assert all(x.contains0()for x in f[n+1:])
        return f[:n+1]+[z]*max(0,n+1-len(f))
    gs=(a-1)**2*S2**2*D*E
    if kn_frame:gs*=D
    if role[1]==0:gs*=S2
    k=[fit(sc((-1)**i/sep(gs),det([[cols[j][r]for j in range(4)if j!=i]for r in range(3)])),n)
       for i,n in enumerate((4,5,2,3))]
    k0,k1,k2,k3=k
    W=fit(add(mul(k0,k3),mul([2*one,2*one],mul(k0,k2)),sc(-one,mul(k1,k2))),7)
    mid=[2*one,2*one]
    LX,LR=[add(a0[i],mul(mid,a1[i]))for i in (0,1)]
    c0=sub(mul(LX,b0[1]),mul(LR,b0[0]))
    c1=add(mul(LX,b1[1]),mul(a1[0],b0[1]),sc(-one,mul(LR,b1[0])),sc(-one,mul(a1[1],b0[0])))
    c2=sub(mul(a1[0],b1[1]),mul(a1[1],b1[0]))
    C0,C1,C2=[sc(one/sep(D*S2*E*(a-1)**2),f)for f in (c0,c1,c2)]
    q=[M([z]*i+Q)for i in range(4)]
    O=[q[2]**2-q[1]*q[3],q[0]*q[3]-q[1]*q[2],q[1]**2-q[0]*q[2]]
    s0=sc(one if kn_frame else 2*D,mul(Cn,O)); s1=sc(cs,mu(Kn))
    GH=sum_b(bm(flat(L),I),bm(flat(P),U))
    HH=sum_b(bm([s0],GH),bm([s1],bm(flat(O),I)))
    c2,c1=HH[3],add(HH[2],U0(HH[3]))
    c0=add(HH[1],U0(c1))
    sh=[2*one,one]
    p0=add(c0,mul(sh,c1),mul(mul(sh,sh),c2))
    p1=add(c1,sc(2*one,mul(sh,c2)))
    if role!=DEFAULT_ROLE:p0,p1,c2=fit(p0,6),fit(p1,5),fit(c2,4)
    Gscale=D*S2*(S2 if role[1]==0 else one)
    P0,P1,P2=[sc(one/sep(Gscale),f)for f in (p0,p1,c2)]
    N=fit(add(mul(sub(mul(P2,C0),mul(C2,P0)),k2),
              mul(sub(mul(P2,C1),mul(C2,P1)),k3)),9)
    main=W,N,k,(C0,C1,C2),(P0,P1,P2),O,(BR[1]+2*(a+1)*BR[2])/sep(2*D*Fs),add(BG[1],sc(2*(a+1),BG[2]))
    if include_BR:return (*main,BR)
    if not receipts:return main
    # Compare each third role directly, without fitting z or w.
    f=mu(Kn); g=mu(U0(Kn)); t=mu(f)
    mu1=[peval(g,d),-peval(f,d)]
    oldscale=D*H*(a-1)**2*S2*peval(R,d)
    Ab=sub(mul(BR,mu1),sc(oldscale,p))
    Bb=sub(sc(peval(t,d),BR),sc(oldscale,sub([4*E],p)))
    mb1=[M(mul(P,g)),-M(mul(P,f))]
    mb2=M(mul(P,t))
    cutb=sub(mul(k2,Ab),mul(k0,Bb))
    kd=peval(Kn,d)
    if kn_frame:
        HH=[sc(one/sep(Gscale),v)for v in HH]
        GH=[sc(one/sep(Gscale),v)for v in GH]
    hg=add(*(sc(d**j,v)for j,v in enumerate(HH)))
    mh=add(*(sc(M(U0N),v)for j,v in enumerate(HH)for U0N in ([z]*j+P,)))
    aa=q[0]*q[2]-q[1]**2
    bb=2*q[1]*q[2]*q[3]-q[0]*q[3]**2-q[2]**3
    dd=sub(sc(aa,add(*(sc(q[j+1],GH[j])for j in range(3)))),sc(bb,GH[3]))
    sumread=sub(mul(k2,mb1),sc(mb2,k0))
    if kn_frame:
        # c_s/K_n(a)=-3, c_s/K_n(1)=3 S2.
        numer=add(mh,sc(3*S2 if role[1]==0 else -3*one,mul(f,dd)))
        cutw=sub(mul(mul(BR,hg),sumread),mul(numer,cutb))
    else:
        numer=add(sc(kd,mh),sc(2*D*cs,mul(f,dd)))
        cutw=sub(sc(kd,mul(mul(BR,hg),sumread)),mul(numer,cutb))
        if role[0]==1:cutw=sc(-one/sep(D*S2**2),cutw)
    return (*main,cutb,cutw)

def resultant(f,g,u):
    one,zero,sep,margin=(u[k]for k in ("one","zero","sep","margin"))
    d=one
    while len(g)>1:
        m,n=len(f)-1,len(g)-1
        if g[-1].contains0():return None
        if m<n:
            if m*n%2:d=-d
            f,g=g,f
            continue
        lead=sep(g[-1])
        r=f[:]
        for i in range(m-n,-1,-1):
            v=r[n+i]/lead
            for j in range(n):
                r[i+j]-=v*g[j]
        r=r[:n]
        if r[-1].contains0():return None
        if m*n%2:d=-d
        d=d*lead**(m-(n-1))
        f,g=g,r
    return d*g[0]**(len(f)-1)

def newton(v,a0,h,u):
    one,zero,add,mul,scale=(u[k]for k in ("one","zero","add","mul","scale"))
    w=[zero];q=[one]
    for k in range(len(v)):
        w=add(w,scale(q,v[0]))
        if len(v)>1:
            v=[(c-b)/(k+1)for b,c in zip(v,v[1:])]
            q=mul(q,[-a0/h-k,one/h])
    return w


def exact_cover(co,Ball,depth=90):
    # On a half-line map x = sign*t/(1-t); the Bernstein scale in
    # each coefficient is binomial(N,i). Work in raw dyadic ints.
    from math import comb
    U=Ball.unit
    M=1<<188
    shift=max(0,max(v.bound().bit_length()for v in co)-1600)
    raw=[(v.lo>>shift,-((-v.hi)>>shift))for v in co]
    n=len(co)-1
    den=[comb(n,i)for i in range(n+1)]
    roots=[]
    visited=0
    def fsign(a,b):
        return 1 if a>0 else -1 if b<0 else 0
    def at_frac(p,q,sign):
        l,r=raw[-1]
        for a,b in raw[-2::-1]:
            if sign<0:l,r=-r,-l
            l=a+l*p//q
            r=b-((-r*p)//q)
        return fsign(l,r)
    for sign in (-1,1):
        p=[(v,w)if sign>0 or i%2==0 else (-w,-v)for i,(v,w)in enumerate(raw)]
        stack=[([l//z for (l,r),z in zip(p,den)],[-((-r)//z)for(l,r),z in zip(p,den)],0,M,0)]
        while stack:
            l,r,b0,b1,e=stack.pop()
            visited+=1
            if visited%500==0:print("certified subdivision",sign,visited,e,len(roots),flush=True)
            if min(l)>0 or max(r)<0:continue
            sig=[fsign(a,b)for a,b in zip(l,r)]
            if all(sig) and sum(x!=y for x,y in zip(sig,sig[1:]))==1:
                l0,r0=b0,b1
                ql=sig[0]
                while r0==M or r0-l0>M>>depth:
                    w=r0-l0
                    for t0 in (l0+w//2,l0+w//4,r0-w//4):
                        if t0<=l0 or t0>=r0 or t0==M:continue
                        v=at_frac(t0,M-t0,sign)
                        if not v:continue
                        if v==ql:l0=t0
                        else:r0=t0
                        break
                    else:break
                b0,b1=l0,r0
                if b1<M and b1-b0<=M>>depth:
                    l0=b0*U//(M-b0);r0=-((-b1*U)//(M-b1))
                    roots.append((l0,r0)if sign>0 else(-r0,-l0))
                    continue
                # The partially shrunk endpoints apply only after a
                # definite one-variation test; no skipped subinterval.
                # If no further sign is available, retain that bracket.
                if b1<M:
                    l0=b0*U//(M-b0);r0=-((-b1*U)//(M-b1))
                    roots.append((l0,r0)if sign>0 else(-r0,-l0))
                    continue
                raise ArithmeticError("unexpected unresolved unbounded bracket")
            if e==depth or not any(sig):
                if b1==M:raise ArithmeticError("unexpected unresolved tail")
                l0=b0*U//(M-b0);r0=-((-b1*U)//(M-b1))
                roots.append((l0,r0)if sign>0 else(-r0,-l0))
                continue
            LL,LR,RL,RR=[l[0]],[r[0]],[l[-1]],[r[-1]]
            while len(l)>1:
                l=[(a+b)>>1 for a,b in zip(l,l[1:])]
                r=[(a+b+1)>>1 for a,b in zip(r,r[1:])]
                LL.append(l[0]);LR.append(r[0]);RL.append(l[-1]);RR.append(r[-1])
            mid=(b0+b1)//2
            stack.extend(((LL,LR,b0,mid,e+1),(RL[::-1],RR[::-1],mid,b1,e+1)))
    merged=[]
    for l,r in sorted(roots):
        if merged and merged[-1][1]>=l:
            merged[-1]=(merged[-1][0],max(merged[-1][1],r))
        else:merged.append((l,r))
    print("exact cover nodes",visited,flush=True)
    return [Ball(l,r)for l,r in merged]



def joint_cover(F,G,Ball,depth=82,required=(),either=()):
    from math import comb
    U=Ball.unit;T=1<<depth
    records=[]
    if (all(p[-1].contains0() for p in (F,G,*required)) and
        (not either or any(p[-1].contains0()for p in either))):
        return None
    def split(lo,hi):
        A,B,C,D=[lo[0]],[hi[0]],[lo[-1]],[hi[-1]]
        while len(lo)>1:
            lo=[(a+b)>>1 for a,b in zip(lo,lo[1:])]
            hi=[(a+b+1)>>1 for a,b in zip(hi,hi[1:])]
            A.append(lo[0]); B.append(hi[0])
            C.append(lo[-1]);D.append(hi[-1])
        return (A,B),(C[::-1],D[::-1])
    for sign in (-1,1):
        boxes=[]
        for co in (F,G,*required,*either):
            d=len(co)-1
            c=[comb(d,i)for i in range(d+1)]
            a,b=zip(*[(x.lo,x.hi)if sign>0 or i%2==0 else(-x.hi,-x.lo)for i,x in enumerate(co)])
            boxes.append(([v//s for v,s in zip(a,c)],[-((-v)//s)for v,s in zip(b,c)]))
        stack=[(tuple(boxes),0,T,0)]
        while stack:
            allrows,i,j,k=stack.pop()
            apart=[min(l)>0 or max(r)<0 for l,r in allrows]
            if any(apart[:2+len(required)])or (either and all(apart[2+len(required):])):
                continue
            if k==depth or all(not any(a>0 or b<0 for a,b in zip(l,r))for l,r in allrows[:2+len(required)]):
                if j==T: return None
                xl=i*U//(T-i);xr=-((-j*U)//(T-j))
                records.append((xl,xr)if sign>0 else(-xr,-xl))
                continue
            cc=list(zip(*(split(*r)for r in allrows)))
            m=(i+j)//2
            stack.extend(((cc[0],i,m,k+1),(cc[1],m,j,k+1)))
    merged=[]
    for x,y in sorted(records):
        if merged and x<=merged[-1][1]:
            merged[-1]=(merged[-1][0],max(y,merged[-1][1]))
        else:merged.append((x,y))
    return [Ball(x,y)for x,y in merged]


def y_guard(a,u,data,CPA):
    (one,zero,add,mul,scale,sub,peval,M,mu)=(u[k]for k in ("one","zero","add","mul","scale","sub","peval","M","mu"))
    K,C,ga,Q,model,_=data(u,(one,a,2*a-1))
    Ux,Bx=model([zero,zero]+[v/(j+2)for j,v in enumerate(K)])
    p=add([zero,one],Bx)
    f=mu(K)
    q=[M([zero]*j+Q)for j in range(4)]
    O=u["omega_polynomial"](q,lambda a,b:a*b,lambda a,b:a-b)
    S=mul(C,O)
    def fit(q,m):
        assert all(c.contains0()for c in q[m+1:])
        return q[:m+1]
    # z is the array's outer variable and y its coefficient variable.
    N=[add(scale(S,k),scale(f,o))for k,o in zip(K,O)]
    T=[sub(scale(S,i),scale(f,j))for i,j in zip(f,S)]
    D2=T[3];D1=add(T[2],[zero]+D2);D0=add(T[1],[zero]+D1)
    Dd=[fit(c,2)for c in (D0,D1,D2)]
    LX=[[p[1],p[2]],[p[2]]]
    HX=[sub(add([zero,one],[Ux[0]]),mul([2*one,one],p)),add([Ux[1]],p)]
    xadd,xmul,xscale=(u[k]for k in ("xap","xmul","xsc"))
    Ex=xadd(xmul(LX,N),xmul(HX,Dd))
    # Undo the translation nu=z-y-2; the resultant is unchanged by it.
    cy=[2*one,one]
    C0,C1,C2=CPA
    Cr=[add(C0,scale(mul(cy,C1),-1),mul(mul(cy,cy),C2)),sub(C1,scale(mul(cy,C2),2)),C2]
    Cr=[fit(q,2)for q in Cr]
    Ju=u["ap"]["polynomial_det"](u["ap"]["sylvester"](Ex,Cr))
    # The nonzero generic first-clock infinity terms give y^14:
    # CC_2^3 (degree 3) times E_X at the bounded and moving
    # roots (degrees 5,6), as in the tracked fixed-a proof.
    return fit(Ju,14)

def read_third(a,y,z,u,data,w_given=None,role=DEFAULT_ROLE):
    (one,zero,sep,margin,peval,add,sub,mul,scale,M,RT,mu)=(
      u[k] for k in ("one","zero","sep","margin","peval","add","sub","mul","scale","M","RT","mu"))
    b=2*a-1;old=(one,a,b)
    K,C,ga,Q,model,_=data(u,old)
    T,_,d_old=clocks(a,one,role)
    R=RT(T);f=mu(K)
    UR,BR=model(R); FR=sub(mul(C,UR),BR)
    q=[M([zero]*i+Q)for i in range(4)]
    O=[q[2]**2-q[1]*q[3],q[0]*q[3]-q[1]*q[2],q[1]**2-q[0]*q[2]]
    sy=peval(C,y)*peval(O,y); fy=peval(f,y);oz=peval(O,z)
    N=sy*peval(K,z)+fy*oz;d=sy*peval(f,z)-fy*peval(C,z)*oz
    D=(z-y)
    vx=d;vz=D*N;nu=z-y-2
    JX=[zero,zero]+[v/(i+2)for i,v in enumerate(K)]
    Ux,Bx=model(JX);Px=add([zero,one],Bx)
    lX=Px[1]+(y+z)*Px[2]
    tX=y+peval(Ux,z)+nu*peval(Px,y)
    lR=BR[1]+(y+z)*BR[2]
    tR=peval(UR,z)+nu*peval(BR,y)
    cX=lX*vz+tX*vx; cR=lR*vz+tR*vx
    if margin(cX) or margin(cR):return "early",min(v for v in (margin(cX),margin(cR))if v),None,None
    F=sub(scale(mul([-y,one],K),vx),scale(f,vz))
    J=lambda p:[zero]+[v/(i+1)for i,v in enumerate(p)]
    _,BJ=model(J(F)); U1,B1=model(mu(F));FI=sub(mul(C,U1),B1)
    cf=peval(BJ,y);beta=peval(BR,y)
    cb=beta*peval(mu(F),d_old)-cf*peval(R,d_old)
    if w_given is None:
        H=mul(mul(Q,[-y,one]),[-z,one])
        dw=M(H)
        if dw.contains0():return "w pole",0,margin(cb),None
        w=M([zero]+H)/dw
    else:w=w_given
    ow=peval(O,w)
    cw=beta*(sy*peval(mu(F),w)+fy*ow*peval(FI,w))-cf*(sy*peval(R,w)+fy*ow*peval(FR,w))
    return "third",0,margin(cb),margin(cw)


def unused_old_terminal_poly(u,role=DEFAULT_ROLE):
    one,zero,RT,add,mul=(u[k]for k in ("one","zero","RT","add","mul"))
    if role[1]==0:
        r0,r1,r2=[sum(u[k]) for k in ("R0","R1","R2")]
        return [r0-r1+r2,2*r1-4*r2,4*r2] if role[0]==2 else [r0,r1,r2]
    if role[0]==2:
        R=[[r0-r1+r2,2*r1-4*r2,4*r2]for r0,r1,r2 in zip(u["R0"],u["R1"],u["R2"])]
        out=R[-1]
        for v in R[-2::-1]:out=add([zero]+out,v)
        return out
    if role[1]==1:return RT(one)
    R=[([r] if role[0]==0 else list(v))for r,v in zip(RT(one),zip(u["R0"],u["R1"],u["R2"]))]
    out=R[-1]
    for v in R[-2::-1]:out=add(mul(out,[-one,2*one]),v)
    return out

def old_cover(role=DEFAULT_ROLE):
    u,data,Ball,pr=setup(4608)
    one,zero,sep,peval,cover,tighten,margin=(u[k]for k in ("one","zero","sep","peval","cover","tighten","margin"))
    RT,VT=u["RT"],u["VT"]
    cw,cn,ck,_,_,_,_,ng,no,thd,kg,jg=SHAPES[role]
    extended=bool(jg)
    d_one,d_a=(role[1]==0),(role[1]==1)
    # The exact old factors and caps are proved in the note; no
    # small coefficient or suspect clock is removed numerically.
    a0=-160*one/16+one/512;h=one/16
    times=monotonic(); v=[]
    e0=-4*one+one/512;eh=one/4
    small=[rows(a,u,RT(clocks(a,one,role)[0]),role=role)
            for a in (e0+j*eh for j in range(cn+1))]
    dec=[]
    for k,c in enumerate((8,10)):
        coeffs=[newton([ss[k][j]for ss in small],e0,eh,u)for j in range(c)]
        if k==0:
            assert all(x.contains0()for w in coeffs for x in w[cw+1:])
            coeffs=[w[:cw+1]for w in coeffs]
        dec.append(coeffs)
    kc=[]
    for i,num in ((2,3),(3,4)):
        kc.append([newton([ss[2][i][j]for ss in small[:ck+1]],e0,eh,u)for j in range(num)])
    theta=newton([x[-2]for x in small[:thd+1]],e0,eh,u)
    infinity=u['add'](kc[0][2],kc[1][3]) if extended else None
    if extended:sep(infinity[-1])
    def old(a):
        Gd=(4*a*a-7*a+1 if d_one else a**5-14*a**4+60*a**3-90*a*a+45*a-6 if d_a else 2*a**3-14*a*a+23*a-9)
        return (a-1)**3*(a-2)**2*(a-3),Gd,peval(theta,a)
    def graph_value(a):
        d,n=[[peval(p,a)for p in row]for row in kc]
        H,Gb,th=old(a)
        p=resultant(d,n,u)
        assert p is not None
        fac=H**5*(3*a-5)**2*Gb*th**2
        if d_a or d_one:fac*=a-(3 if d_one else 2)
        return p/sep(fac)
    B40=newton([graph_value(a0+j*h)for j in range(ng+1)],a0,h,u)
    for a in (31*one/128,971*one/128,100*one):
        assert (peval(B40,a)-graph_value(a)).contains0()
    Bp=unused_old_terminal_poly(u,role)
    B32=u["quo"](u["quo"](B40,Bp),Bp)
    Gd=[-9*one,23*one,-14*one,2*one]
    if extended:
        if d_a or d_one:
            e=[-17*one,39*one,-24*one,4*one]
            B32=u["quo"](u["quo"](B32,e),e)
            Gd=([one,-7*one,4*one] if d_one else [-6*one,45*one,-90*one,60*one,-14*one,one])
        assert len(B32)==len(B40)-2*(len(Bp)-1)-(6 if d_a or d_one else 0)
        def ker_value(a):
            T,tau,_=clocks(a,one,role)
            A,B,den=kernel_models(a,u,RT(T),RT(tau),VT(T),role)
            q=resultant(A,B,u)
            assert q is not None
            return q/sep(den)
        ker=newton([ker_value(a0+j*h)for j in range(kg+1)],a0,h,u)
        sep(ker[-1])
        for a in (one/16,27*one/16,83*one/32,101*one/32):
            assert (peval(ker,a)-ker_value(a)).contains0()
        u["quo"](B32,ker)  # Kernel factor needs no further restore.
        restore=[theta,Gd,B32,infinity]
    else:
        restore=[theta,Gd,B32]
    print("component and graph polynomial interpolation",monotonic()-times,flush=True)
    def value(a):
        C0,C1=[[peval(p,a)for p in cc]for cc in dec]
        H,Gb,th=old(a)
        p=resultant(C0,C1,u)
        if p is None:
            print("pivot fallback",a,flush=True)
            ap=u["ap"]
            ss=ap["sylvester"]([[v]for v in C0],[[v]for v in C1])
            p=pr["numeric_det"]([[v[0]for v in r]for r in ss])
        fac=H**27*(3*a-5)**2*Gb**6*th**2*peval(B40,a)**2
        if extended:fac*=peval(infinity,a)**2*peval(ker,a)**2
        if d_a or d_one:fac*=(a-(3 if d_one else 2))**6*(4*a**3-24*a*a+39*a-17)**4
        return p/sep(fac)
    for i in range(no+1):
        v.append(value(a0+i*h))
        if i%40==0:print("sample",i,monotonic()-times,flush=True)
    print("interpolate",flush=True)
    F=newton(v,a0,h,u)
    for a in (313*one/32+one/256,911*one/64+one/128,20*one):
        assert (peval(F,a)-value(a)).contains0()
    sep(F[-1]);print("leading",F[-1], "cover",flush=True)
    aa=exact_cover(F,Ball,155)

    print("core old",len(aa),flush=True)
    aa=[(a,F,0)for a in aa]
    for mode,pp in enumerate(restore,1):
        sep(pp[-1])
        bb=cover(pp,85)
        print("restore",mode,len(bb),flush=True)
        aa.extend((a,pp,mode)for a in bb)
    denbits=280
    shift=Ball.bits-denbits
    clip=lambda x:(x.lo>>shift,-((-x.hi)>>shift))
    boxes=[(clip(a),mode)for a,_,mode in aa]
    polys=[[],*[list(map(clip,v))for v in restore]]
    seen=[sum(mode==j for _,mode in boxes)for j in range(len(restore)+1)]
    assert tuple(seen)==OLD_BOX_COUNTS[role],seen
    print('Core/restore box counts:',seen,flush=True)
    return denbits,boxes,polys

def lift_old(denbits,boxes,polys,role=DEFAULT_ROLE):
    u,data,Ball,pr=setup(1536)
    one,zero,sep,peval,cover,tighten,margin=(u[k]for k in ("one","zero","sep","peval","cover","tighten","margin"))
    times=monotonic()
    e0=-4*one+one/512;eh=one/4
    RT=u["RT"]
    da,db,dk,dp,dc,dd,dw,*_=SHAPES[role]
    more=[rows(a,u,RT(clocks(a,one,role)[0]),True,role=role)
          for a in (e0+j*eh for j in range(dw+1))]
    def tab(f,ny,na):
        return [newton([(v[j] if j<len(v)else zero) for v in (f(r)for r in more[:na+1])],e0,eh,u)
                for j in range(ny+1)]
    raw_tables=[tab(lambda row:row[0],7,da),tab(lambda row:row[1],9,db)]
    raw_tables+=[tab(lambda row,i=i:row[2][i],n,dk)for i,n in enumerate((4,5,2,3))]
    raw_tables+=[tab(lambda row,i=i,j=j:row[i][j],n,d)for i,d,ns in ((3,dc,(2,2,1)),(4,dp,(6,5,4)))for j,n in enumerate(ns)]
    raw_tables+=[tab(lambda row:row[-2],6,dd),tab(lambda row:row[-1],11,dw)]
    def tightval(P,x):
        m=(x.lo+x.hi)//2
        d=[i*v for i,v in enumerate(P)if i]
        if not d:return P[0]
        return peval(P,Ball(m))+Ball(x.lo-m,x.hi-m)*peval(d,x)
    def eval_a(table,a):return [tightval(co,a)for co in table]
    print("same-root local coefficient tables",monotonic()-times,flush=True)
    up=Ball.bits-denbits
    rb=lambda t:Ball(t[0]<<up,t[1]<<up)
    olds=[list(map(rb,p))for p in polys]
    aa=[(rb(t),olds[mode],mode)for t,mode in boxes]
    Bp=unused_old_terminal_poly(u,role)
    cnt=[0,0,0,0,0,0]
    nc=sum(mode==0 for _,_,mode in aa)
    bad=[];tail=[]; core=None
    for i,(a0,ap,mode) in enumerate(aa):
        if i==nc:
            core=cnt[:]
            if role!=DEFAULT_ROLE:print("Core",nc,"old boxes; paid lift counts",core,"bad / tail",len(bad),len(tail),flush=True)
            else:
                assert core==[13,0,0,26,26,0] and not bad and not tail,(core,bad,tail)
                print("Core 145 old boxes: 13 joint bands and 26 strict early cuts.",flush=True)
        # The degree-307 bracket is already directed. For the degree
        # ≤32 restores only, use a cheap further Newton intersection.
        a=(tighten(ap,a0)or a0) if mode else a0
        forbidden=(a-1,a-2,a-3,3*a-5,a**3-7*a*a+10*a-2,a*a-4*a+2,4*a**3-24*a*a+39*a-17,peval(Bp,a))
        if any(x.contains0()for x in forbidden):
            bad.append((i,"old guard",a0))
            print("bad",bad[-1],flush=True)
            continue
        W,N,k,Cpa,PP,Op,th,lam,cutb,cutw=rows(a,u,RT(clocks(a,one,role)[0]),True,role=role)
        W,N,*rest=map(lambda p:eval_a(p,a),raw_tables)
        k0,k1,d,n,*rest=rest
        Cpa=rest[:3];PP=rest[3:6];cutb,cutw=rest[6:]
        quo=u["quo"]
        if mode==1:
            # Exact identity at every zero of Theta via matching first
            # two entries of a_0+2(a+1)a_1, no Delta division.
            if not margin(lam[-1]):
                bad.append((i,"Theta restore divisor lead",a))
                continue
            W,N=quo(W,lam),quo(N,lam)
        elif mode==2:
            # Exact cofactor/recenter identities at Gb=0. Physical y≠b.
            g=[-clocks(a,one,role)[2],one]
            W=quo(quo(W,g),g);N=quo(quo(quo(N,g),g),g)
        elif mode==3:
            if not margin(d[-1]):
                bad.append((i,"B32 d leading",a))
                continue
            r=n[:]
            for j in (1,0):
                c=r[2+j]/d[2]
                for k in (1,0):
                    r[j+k]-=c*d[k]
            if not margin(r[1]):
                bad.append((i,"B32 subresultant lead",a))
                continue
            y0=-r[0]/r[1]
            g=[-y0,one]
            W=quo(W,g);N=quo(N,g)
            if margin(th):
                W=quo(W,g)
        elif mode==4:
            # Only the exactly vanishing first-clock infinity coefficients.
            assert role!=DEFAULT_ROLE and W[-1].contains0() and N[-1].contains0()
            W,N=W[:-1],N[:-1]
        pp,qq=(W,N)if margin(W[-1])else (N,W)
        yy=joint_cover(pp,qq,Ball,either=(cutb,cutw))
        if yy is None:
            print("J14 infinity guard",i,mode,a,flush=True)
            Jg=y_guard(a,u,data,Cpa)
            if not margin(Jg[-1]):
                bad.append((i,"y infinity fallback lead",a))
                continue
            yy=joint_cover(pp,qq,Ball,required=(Jg,),either=(cutb,cutw))
            if yy is None:
                bad.append((i,"y infinity joint with guard",a))
                continue
        for y0 in yy:
            y=tighten(pp,y0)or y0
            y=tighten(qq,y)or y
            cnt[0]+=1
            if margin(peval(pp,y))or margin(peval(qq,y)):
                cnt[1]+=1
                continue
            cb0,cw0=margin(tightval(cutb,y)),margin(tightval(cutw,y))
            if cb0 and cw0:
                cnt[5]+=1
                continue
            zden=tightval(d,y);znum=tightval(n,y)
            CC=[tightval(f,y)for f in Cpa]; EE=[tightval(f,y)for f in PP]
            pair=None
            if margin(EE[2]):
                from math import isqrt
                Dq=EE[1]*EE[1]-4*EE[0]*EE[2]
                if Dq.hi<0:
                    cnt[4]+=1
                    continue
                sq=Ball(isqrt(max(0,Dq.lo)*Ball.unit),isqrt(Dq.hi*Ball.unit)+1)
                lo=(-EE[1]-sq)/(2*EE[2]);hi=(-EE[1]+sq)/(2*EE[2])
                if max(lo.lo,hi.lo)>min(lo.hi,hi.hi):
                    pair=[(lo,y+2+hi),(hi,y+2+lo)]
                else:
                    pair=[(Ball(min(lo.lo,hi.lo),max(lo.hi,hi.hi)),None)]
            if margin(zden):
                vv0=znum/zden
                if pair is None: nus=[(vv0,None)]
                else:
                    nus=[]
                    for vv,w_given in pair:
                        l0,r0=max(vv0.lo,vv.lo),min(vv0.hi,vv.hi)
                        if l0<=r0:nus.append((Ball(l0,r0),w_given))
                    if not nus:cnt[4]+=1
            elif pair is not None:
                nus=pair
            else:
                # Never divide a box containing a zero cofactor.
                L0,L1=[EE[2]*CC[h]-CC[2]*EE[h]for h in (0,1)]
                if margin(L1):
                    nus=[(-L0/L1,None)]
                elif margin(CC[2])or margin(EE[2]):
                    cf=CC if margin(CC[2]) else EE
                    nus=[(tighten(cf,h)or h,None) for h in cover(cf,90)]
                elif margin(L0):
                    tau=-L1/L0
                    if margin(peval(CC[::-1],tau))or margin(peval(EE[::-1],tau)):
                        cnt[4]+=1
                        continue
                    if margin(tau):nus=[(one/tau,None)]
                    else:nus=None
                else:nus=None
                if nus is None:
                    print("quadratic exceptional",i,mode,a,y,CC,EE,flush=True)
                    cnt[2]+=1
                    continue
                print("quadratic lift",i,mode,a,y,len(nus),flush=True)
            for vv,w_given in nus:
                z=y+2+vv
                cnt[3]+=1
                if margin(peval(CC,vv))or margin(peval(EE,vv))or margin(zden*vv-znum):
                    cnt[4]+=1
                    continue
                rc=read_third(a,y,z,u,data,w_given,role=role)
                if rc[0]=="early":cnt[4]+=1
                elif (cb0 or rc[2]) and (cw0 or rc[3]):cnt[5]+=1
                else:tail.append((i,a,y,z,rc,bool(cb0),bool(cw0)))
                print("lift",i,mode,a,y,z,rc[0],bool(rc[2]),bool(rc[3]),flush=True)
        if i%4==0:print("processed",i,mode,cnt,monotonic()-times,flush=True)
    assert core is not None and cnt[2]==0 and not bad and not tail,(cnt,bad,tail)
    labels=("1","a","b")
    T,d=role
    print(f"Affine zero-mask terminal {labels[T]}, penultimate {labels[3-T-d]}: all joint and paid lifts cut.",cnt,flush=True)

def check_formal_residue(role=DEFAULT_ROLE):
    d_one,d_a=(role[1]==0),(role[1]==1)
    if d_one or d_a:
        from sympy import QQ
        from sympy.polys.rings import ring
        K,a=ring('a',QQ)
        shared=run_path(str(Path(__file__).resolve().with_name('sdirk16-affine-linked-terminal-one-third-replay.py')))
        A,X,G,D,S2,e,H,_,b,Q,Kn,Cn,J,_,_=shared['affine'](K,a,[K.zero]*7)
        assert Kn[2,].gcd(e)==K.one and J(X*Kn).evaluate(X,b).gcd(e)==K.one
        assert not (J(Kn)-Kn).evaluate(X,b).rem(e)
        if d_one:
            P=Q.exquo(X-1)
            L=(Kn-G(Kn[2,])*P).exquo(G(S2))
            assert L==-G(D)-G((3*a-5)*(a-3))*(X-G(a))
            (2*G(H)*(X-1)-G(Kn[2,])*Cn).exquo(G(S2))
            assert Kn.evaluate(X,K.one)==D and Cn[1,].evaluate(a,3)==-24
            assert Cn.evaluate(X,K.one)==(a-3)*S2*(4*a*a-7*a+1)
        else:
            assert Cn[1,].evaluate(a,2)==-6
            assert Cn.evaluate(X,a)==-(a-2)*(a**5-14*a**4+60*a**3-90*a*a+45*a-6)
    p=1000033
    from math import isqrt
    assert all(p%d for d in range(2,isqrt(p)+1))
    class M:
        def __init__(self,x=0): self.x=(x.x if isinstance(x,M) else x)%p
        def __add__(self,o): return M(self.x+M(o).x)
        __radd__=__add__
        def __sub__(self,o): return M(self.x-M(o).x)
        def __rsub__(self,o): return M(M(o).x-self.x)
        def __mul__(self,o): return M(self.x*M(o).x)
        __rmul__=__mul__
        def __neg__(self): return M(-self.x)
        def __truediv__(self,o): assert M(o).x; return M(self.x*pow(M(o).x,p-2,p))
        def __rtruediv__(self,o): return M(o)/self
        def __pow__(self,k): return M(pow(self.x,k,p))
        def __repr__(self): return repr(self.x)
        def __bool__(self): return bool(self.x)
        def contains0(self): return not self
    zero,one=M(0),M(1)
    def sep(x): assert x;return x
    def margin(x):return bool(x)
    def add(*P):
        return [sum(r[i]for r in P if i<len(r))for i in range(max(map(len,P)))]
    def scale(P,k): return [k*v for v in P]
    def sub(f,g):return add(f,scale(g,-1))
    def mul(f,g):
        a=[zero]*(len(f)+len(g)-1)
        for i,v in enumerate(f):
            for j,w in enumerate(g):a[i+j]+=v*w
        return a
    def peval(f,x):
        a=zero
        for v in f[::-1]:a=a*x+v
        return a
    def quo(f,g):
        r=f[:];q=[zero]*max(0,(len(f)-len(g)+1))
        for i in range(len(q)-1,-1,-1):
            q[i]=r[i+len(g)-1]/sep(g[-1])
            for j,v in enumerate(g):r[i+j]-=q[i]*v
        assert not any(r)
        return q
    def det(A):
        A=[r[:]for r in A]
        d=one
        for i in range(len(A)):
            j=next((j for j in range(i,len(A)) if A[j][i]), None)
            if j is None:return zero
            if j!=i:
                A[i],A[j]=A[j],A[i]
                d=-d
            q=A[i][i];d*=q
            for j in range(i+1,len(A)):
                c=A[j][i]/q
                for k in range(i+1,len(A)):A[j][k]-=c*A[i][k]
        return d
    def sres(f,g,u):
        h=resultant(f,g,u)
        if h is not None:return h
        n,m=len(f)-1,len(g)-1
        return det([[zero]*j+l[::-1]+[zero]*(k-j-1)for l,k in ((f,m),(g,n))for j in range(k)])
    mm=list(map(M,[2,3,11,13,17,23,37] if d_one else [2,3,7,13,23,41,67] if role==(2,1) else [3,5,7,11,19,29,43]))
    def mean(f):return sum(mm[i]*v for i,v in enumerate(f))
    u=dict(one=one,zero=zero,sep=sep,margin=margin,peval=peval,add=add,scale=scale,sub=sub,mul=mul,quo=quo,M=mean)
    from itertools import product
    mrows=[[mm[i+j] for j in range(5)] for i in range(3)]+[[mm[i+j+1]/(j+1)for j in range(5)]for i in range(2)]
    di=sep(det(mrows))
    def solve(rhs):
        return [det([[v[k]if k!=j else rhs[i]for k in range(5)]for i,v in enumerate(mrows)])/di
                for j in range(5)]
    R0=solve([one,zero,zero,one,zero]);R1=solve([zero,one,zero,zero,one]);R2=solve([zero,zero,one,zero,zero])
    def RT(x):return [r0+x*r1+x*x*r2 for r0,r1,r2 in zip(R0,R1,R2)]
    V0=solve([zero,zero,zero,one,zero]);V1=solve([zero,zero,zero,zero,one])
    def VT(x):return [v0+x*v1 for v0,v1 in zip(V0,V1)]
    u.update(RT=RT,VT=VT,R0=R0,R1=R1,R2=R2)
    def trim(f):
        while len(f)>1 and not f[-1]:f.pop()
        return f
    def gcd(f,g):
        f,g=trim(f[:]),trim(g[:])
        while any(g):
            r=f[:]
            while len(r)>=len(g) and any(r):
                c=r[-1]/g[-1];shift=len(r)-len(g)
                for j,v in enumerate(g):r[j+shift]-=c*v
                r=trim(r)
            f,g=g,r
        return scale(f,one/f[-1])
    h1,h2,h3=[-one,one],[-2*one,one],[-3*one,one]
    H=mul(mul(mul(h1,h1),h1),mul(mul(h2,h2),h3))
    h=[-5*one,3*one]
    gb=([one,-7*one,4*one] if d_one else [-6*one,45*one,-90*one,60*one,-14*one,one] if d_a else
        [-9*one,23*one,-14*one,2*one])
    E=[-17*one,39*one,-24*one,4*one]
    def mpow(v,k):
        r=[one]
        for i in range(k):r=mul(r,v)
        return r
    aa=M(-2000)
    _,tail_N,tail_k,tail_P,tail_C,_,_,ng,_,thd,kg,jg=SHAPES[role]
    graph_cap=5*tail_k-2
    pairs=[rows(a,u,RT(clocks(a,one,role)[0]),include_BR=True,role=role)
           for a in (aa+i for i in range(graph_cap+7))]
    theta=trim(newton([r[-3] for r in pairs[:thd+1]],aa,one,u))
    assert len(theta)==thd+1
    assert all(peval(theta,aa+i).x==r[-3].x for i,r in enumerate(pairs))
    B=trim(newton([sres(r[2][2],r[2][3],u)for r in pairs[:graph_cap+1]],aa,one,u))
    assert len(B)==graph_cap+1
    assert all(peval(B,aa+i).x==sres(r[2][2],r[2][3],u).x for i,r in enumerate(pairs))
    B40=trim(quo(quo(quo(quo(B,mpow(H,5)),mpow(h,2)),gb),mpow(theta,2)))
    Bp=unused_old_terminal_poly(u,role)
    if d_a or d_one:
        B40=trim(quo(B40,h3 if d_one else h2))
        B32=trim(quo(quo(B40,mpow(Bp,2)),mpow(E,2)))
        assert len(gcd(B32,E))==1
        assert all(len(gcd(E,q))==1 for q in (H,h,gb,theta))
    else:
        B32=trim(quo(B40,mpow(Bp,2)))
        if role[0]!=0:assert len(gcd(B32,E))==1
    assert len(B40)==ng+1 and len(B32)==len(B40)-2*(len(Bp)-1)-(6 if d_a or d_one else 0)
    assert all(len(gcd(B40,q))==1 for q in [H,h,gb,theta])
    assert len(gcd(B32,Bp))==1
    assert len(gcd(B32,[i*v for i,v in enumerate(B32)if i]))==1
    leading={
        (0,2):(798873,324464,916031,79252), (0,1):(563111,324464,624070,151375),
        (1,2):(451433,456688,582011,5595), (1,0):(837576,535970,None,534045),
        (2,1):(788057,91456,62104,297704), (2,0):(784716,143814,None,355516),
    }[role]
    assert all(c is None or p[-1].x==c for p,c in zip((B,theta,B40,B32),leading))

    if jg:
        g2=trim(newton([r[2][2][2]for r in pairs[:tail_k+1]],aa,one,u))
        n3=trim(newton([r[2][3][3]for r in pairs[:tail_k+1]],aa,one,u))
        infinity=add(g2,n3)
        print("J infinity degree, lead",len(infinity)-1,infinity[-1],flush=True)
        jlead,klead={(0,1):(469994,401884),(1,2):(864691,28748),
                    (1,0):(817947,640305),(2,1):(47820,260204),
                    (2,0):(543378,561154)}[role]
        assert len(infinity)==jg+1 and infinity[-1].x==jlead
        assert all(len(gcd(infinity,q))==1 for q in (g2,H,h,theta,gb,E,B40))
        assert len(gcd(infinity,[i*v for i,v in enumerate(infinity) if i]))==1
        print("Reciprocal infinity divisor coprime to graph/old factors and g2, Delta",flush=True)
        cap0,cap1=(8,9) if d_one else (12,13) if role==(2,1) else (12,10) if d_a else (9,10)
        kv=[]
        for i in range(2*(cap0+cap1)+1):
            a=aa+i
            T,tau,_=clocks(a,one,role)
            A,F,s=kernel_models(a,u,RT(T),RT(tau),VT(T),role)
            kv.append((A,F,sep(s)))
        ker=trim(newton([sres(A,F,u)/s for A,F,s in kv[:kg+1]],aa,one,u))
        assert len(ker)==kg+1 and ker[-1].x==klead
        assert all(peval(ker,aa+i).x==(sres(A,F,u)/s).x for i,(A,F,s) in enumerate(kv))
        assert len(gcd(ker,quo(B32,ker)))==1
        assert len(gcd(ker,[i*v for i,v in enumerate(ker) if i]))==1
        for k,n in ((0,cap0),(1,cap1)):
            lc=trim(newton([item[k][2]for item in kv[:n+1]],aa,one,u))
            assert len(gcd(ker,lc))==1
        print("Kernel graph divisor: degree, lead, divisibility and finite residue roots checked",kg,flush=True)
    def dy(f):return [i*v for i,v in enumerate(f) if i]
    def poly(f,cap):
        P=trim(newton([f(r)for r in pairs[:cap+1]],aa,one,u))
        assert all(peval(P,aa+i).x==f(r).x for i,r in enumerate(pairs))
        return P
    dscale=[-2*one,10*one,-7*one,one]
    s2=[2*one,-4*one,one]
    BR=[poly(lambda row:row[-1][k],18)for k in range(3)]
    L2=poly(lambda row:row[-2][2],20 if d_one else tail_P)
    disc=sub(mul(BR[1],BR[1]),scale(mul(BR[2],BR[0]),4))
    assert len(gcd(theta,dy(theta)))==1 and len(gcd(theta,L2))==1
    assert len(gcd(Bp,dy(Bp)))==1
    assert all(len(gcd(Bp,q))==1 for q in (H,h,gb,theta,dscale,s2,E,BR[2],disc))
    print('Generic graph, leading and restore divisors checked over',p,flush=True)

    assert all(len(gcd(theta,q))==1 for q in (H,h,gb))
    def point_coeff(aa,fun,n_a,n_y):
        return [peval(newton([fun(r)[j] if j<len(fun(r))else zero for r in pairs[:n_a+1]],M(-2000),one,u),aa)
                for j in range(n_y+1)]
    def at_f(f,y):
        l=[f[-1]]
        for x in f[-2::-1]:l=add(mul(l,[y,one]),[x])
        return l
    def centre(a):
        D=a**3-7*a*a+10*a-2;S2=a*a-4*a+2;h=3*a-5
        k1=4*D+2*h*(1+a);k2=-D-2*h;v=k2-3*D
        c0=3*S2*D+3*S2*k1/2+S2*v+v
        c1=S2*k2-v
        return -c0/c1
    for t in map(M,(1,2,3)):
        y=centre(t)
        n=at_f(point_coeff(t,lambda r:r[2][3],tail_k,3),y)
        N=at_f(point_coeff(t,lambda r:r[1],tail_N,9),y)
        C1=point_coeff(t,lambda r:r[3][1],tail_C,2)
        C2=point_coeff(t,lambda r:r[3][2],tail_C,1)
        P1=point_coeff(t,lambda r:r[4][1],tail_P,5)
        P2=point_coeff(t,lambda r:r[4][2],tail_P,4)
        assert n[2] and n[3] and not any(n[:2])
        x=-n[2]/n[3];L1=sub(mul(P2,C1),mul(C2,P1))
        assert x and peval(L1,x+y) and peval(theta,t)
        assert N[9] and N[5] and not any(N[:5])
        print('H tail units',t,[N[9],N[5],n[2],n[3],peval(L1,x+y)])
    t=M(5)/3
    assert rows(t,u,RT(clocks(t,one,role)[0]),role=role)[2][2][2]
    print('h=0: common R/G minor degree two')

if __name__=="__main__":
    shared=run_path(str(Path(__file__).resolve().with_name('sdirk16-affine-linked-terminal-one-third-replay.py')))
    role=shared['OLD_ROLES'][tuple(argv[1:])]
    check_formal_residue(role)
    lift_old(*old_cover(role),role=role)
