"""Full real dispatch of the three remaining early locations. No numerical roots or fitted coefficients."""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from collections import Counter
source=Path(__file__).resolve().parent.parent/"erk12-nineteen-late-surplus-four-three-rigid-tail-exclusion"/"check.py"
with redirect_stdout(StringIO()):
    old=run_path(str(source))
for name in ("I","iv","nz","sep","pp","rootquad","interp","shiftcritical","fixed","H","W0","W1","h","moments","DEN","point","one_root"):
    globals()[name]=old[name]
def pmul(a,b):
    res=[iv(0) for _ in range(len(a)+len(b)-1)]
    for i,u in enumerate(a):
        for j,v in enumerate(b):res[i+j]+=u*v
    return res
def padd(a,b):
    return [(a[i] if i<len(a) else iv(0))+(b[i] if i<len(b) else iv(0)) for i in range(max(len(a),len(b)))]
def synthetic(a,r):
    q=[a[-1]]
    for v in a[-2:0:-1]:q.append(v+r*q[-1])
    assert (a[0]+r*q[-1]).sign() not in (-1,1)
    return q[::-1]
def intv(a,e):
    return sum((v*e**(i+1)/(i+1) for i,v in enumerate(a)),iv(0))
def qvals(z0,z2,zD,D):
    c=((zD-z0)/D-(z2-z0)/2)/(D-2)
    return [z0,(z2-z0)/2-2*c,c]
def JD(S,e):
    return (intv([iv(0)]+S,e),intv([iv(0),iv(0)]+S,e))
def clean_pair(k,D,pc,ab,miss,e,ee,counts):
    a,b=ab;z=miss
    P=lambda x:pp(pc,x)
    sep([a,b,D,iv(2),iv(0)]);nz(P(D)-H(D));nz(P(2))
    if k==3:sep([a,b,iv(1),iv(2),iv(0)])
    elif k==6:sep([D,iv(1),iv(2),iv(0)])
    assert (P(a)-H(a)).sign() not in (-1,1) and (P(b)-H(b)).sign() not in (-1,1)
    PD=P(2);L2=-(4+PD)/(3*PD)
    L=lambda y:interp([iv(2),a,b],[L2,h(a),h(b)],y)
    L0=L(0);L1=L(1);m2=(L2-2*L1+L0)/2
    lc=[L0,L1-L0-m2,m2]
    wm=iv(1)/12
    pcAsc=pc[::-1]
    f=padd([iv(0),iv(0),iv(0),-20*wm,15*wm,-3*wm],
        pmul([14*wm-lc[0],-3*wm-lc[1],-3*wm-lc[2]],pcAsc))
    for w in [iv(2),a,b]: f=synthetic(f,w)
    assert len(f)==3
    U=M=iv(0)
    M0,M1,M2=moments(e)
    for x8 in rootquad(f[2],f[1],f[0]):
        counts["x8"]+=1
        sep([a,b,D,iv(2),iv(0),x8]);nz(P(x8)-H(x8))
        if k==6:sep([x8,iv(1)])
        T=M1-x8*M0;Delta=pc[0]+1
        lin=T*f[2]+5*M2*Delta/4
        con=T*(f[1]+x8*f[2])-5*M2*Delta*z/4
        x9=-con/lin
        sep([a,b,D,iv(2),iv(0),x8,x9])
        if k==6:sep([x9,iv(1)])
        j=1/(P(D)-H(D))
        ell=qvals(iv(0),-4/(3*PD),H(D)*(h(D)-L(D))*j,D)
        N=[iv(1)]
        for root in [iv(2),a,b,x8,x9]:N=pmul(N,[-root,iv(1)])
        m=qvals(-N[0]/P(0),iv(0),-pp(N[::-1],D)*j,D)
        p1=pmul(pcAsc,ell);p2=padd(N,pmul(pcAsc,m))
        assert intv(p1,e).sign() not in (-1,1)
        det=intv(p1,ee)*pp(p2[::-1],e)-intv(p2,ee)*pp(p1[::-1],e)
        counts["gates",nz(det)]+=1
counts=Counter()
for ids in combinations(range(5),2):
    rs=[root for i,root in enumerate(fixed) if i not in ids]
    a,b,c=rs;rev=[iv(1),-a-b-c,a*b+a*c+b*c,-a*b*c]
    rho=[iv(-1),3+rev[1],-(3+2*rev[1]+rev[2]),pp(rev,1)]
    for t in shiftcritical(rev,rs,130):
        one=pp(rev,t); aa=t**3;bb=rev[1]*t*t
        if not rootquad(aa+one,aa+bb-one,-rev[3]):continue
        beta=1-2*t;s=beta;raw=[rho[0]*s**3,rho[1]*s*s,rho[2]*s,rho[3]]
        R2=pp(raw,2);Rp=12*raw[0]+4*raw[1]+raw[2];nz(R2)
        for ff in ids:
            eps=1-fixed[ff];e=eps/s;ee=(1-fixed[next(z for z in ids if z!=ff)])/s
            J1,J2=JD(raw[::-1],e)
            A=R2*(J2-4*J1)+2*Rp*(J2-2*J1); B=2*R2*J1-Rp*(J2-2*J1)
            z=-A/B
            nz(H(z));w3=pp(raw,z)/H(z);nz(w3)
            pc=[u/w3 for u in raw]
            fx=[pc[3],pc[2],pc[1]-2,pc[0]+1]
            qr=synthetic(fx,z);rr=rootquad(qr[2],qr[1],qr[0])
            counts["fixed"]+=1
            if rr:
                counts["pairs"]+=1
                clean_pair(3,iv(1),pc,rr,z,e,ee,counts)
assert (counts["fixed"],counts["pairs"],counts["x8"],counts["gates",-1],counts["gates",1])==(50,23,44,21,23)
print("early 3: 50 endpoint choices; 23 real model pairs; 44 eighth roots; second-honest determinant signs 21 / 23")
def pscale(a,n):return [i*n for i in a]
def roots_big(cs,bits=96):
    n=len(cs)-1
    a=cs[0];nz(a)
    if n==2:return rootquad(*cs)
    ctr=roots_big([(n-i)*c for i,c in enumerate(cs[:-1])],bits)
    bd=3+max(max(abs(v.a),abs(v.b)) for v in cs[1:])//min(abs(a.a),abs(a.b))
    for u in ctr:
        if pp(cs,u).sign() not in (-1,1):raise RuntimeError(("unresolved-crit",n,u,pp(cs,u),cs))
    pts=[-bd*DEN]+[u.mid() for u in ctr]+[bd*DEN]
    assert pts==sorted(pts) and len(pts)==len(set(pts))
    out=[]
    for l,r in zip(pts,pts[1:]):
        if nz(pp(cs,point(l)))!=nz(pp(cs,point(r))):out.append(one_root(cs,l,r,bits))
    sep(out);return out
def ocean(rho,beta,m,n):
    a,c,d,f=rho
    r2=[f,2*d,4*c,8*a]
    rp2=[d,4*c,12*a]
    L=[-n*beta,2*n]
    U=padd(pmul([-n,4*m],r2),pscale(pmul([iv(0),2*n,-4*m],rp2),-1))
    V=pscale(padd(pscale(U,beta),pmul(L,r2)),iv(1)/2)
    A=[f,d,c,2*a];B=[-f,-d,iv(0),iv(0)]
    # A=as^3+rho(s); B=as^3+cs^2-rho(s)=-ds-f.
    O=padd(padd(pmul(V,V),pscale(pmul(pmul(L,padd(pscale(A,4),B)),V),-1)),pmul(pmul(A,pmul(L,L)),r2))
    assert len(O)==9
    return O,U,V,A,B
counts=Counter()
for ids in combinations(range(5),2):
    rs=[root for i,root in enumerate(fixed) if i not in ids]
    a,b,c=rs;rev=[iv(1),-a-b-c,a*b+a*c+b*c,-a*b*c]
    rho=[iv(-1),3+rev[1],-(3+2*rev[1]+rev[2]),pp(rev,1)]
    for ti,t in enumerate(shiftcritical(rev,rs,163)):
        one=pp(rev,t);aa=t**3;bb=rev[1]*t*t
        if not rootquad(aa+one,aa+bb-one,-rev[3]):continue
        beta=1-2*t
        for ff in ids:
            eps=1-fixed[ff];ep2=1-fixed[next(z for z in ids if z!=ff)]
            m,n=JD(rho[::-1],eps)
            O,U,V,A,B=ocean(rho,beta,m,n)
            ls=roots_big(O[::-1])
            counts["octic"]+=1
            counts["s"]+=len(ls)
            for s in ls:
                nz(s);w3=pp(rho,s);nz(w3);nz(pp(rho,2*s))
                valA=pp(A[::-1],s);valB=pp(B[::-1],s);nz(valA)
                z=beta*pp(U[::-1],s)/pp(V[::-1],s)
                b=-valB/valA-z
                y=beta/s
                pc=[rho[0]*s**3/w3,rho[1]*s*s/w3,rho[2]*s/w3,rho[3]/w3]
                nz(pp(pc,y)-H(y))
                clean_pair(6,y,pc,[iv(1),b],z,eps/s,ep2/s,counts)
assert (counts["octic"],counts["s"],counts["x8"],counts["gates",-1],counts["gates",1])==(50,334,624,288,336)
print("early 6 or 7: 50 octics; 334 real half roots; 624 eighth roots; second-honest determinant signs 288 / 336")
