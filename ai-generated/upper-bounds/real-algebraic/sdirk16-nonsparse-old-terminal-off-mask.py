#!/usr/bin/env python3
"""Old masks with either terminal type; optional fresh terminal partitions."""
from pathlib import Path
from runpy import run_path

from sys import argv

assert __debug__

def fresh_terminal_off_mask(*,at_penultimate=False):
    from math import isqrt
    frame=run_path(str(Path(__file__).resolve().parent/
                       "sdirk16-affine-linked-terminal-one-old-a-exclusion.py"))
    u,_,Ball,_=frame["setup"](1536)
    one,zero,peval,sep,margin,cover,tighten,hull,M,mu,add,mul,sub,scale=(
        u[k]for k in ("one","zero","peval","sep","margin","cover","tighten",
                      "hull","M","mu","add","mul","sub","scale"))
    basis=[u[k]for k in ("R0","R1","R2")]
    def roots(P,bits):
        sep(P[-1])
        return [tighten(P,x)or x for x in cover(P,bits)]
    def power(f,j):
        h=[one]
        for _ in range(j):h=mul(h,f)
        return h
    def divided(R,y,z):
        return add(*(scale(mul(power(y,r),power(z,j-1-r)),v)
                     for j,v in enumerate(R[1:],1)for r in range(j)))
    def masked_penultimate(old,T,mask,K,C,Q,QT):
        c=old[mask];kc=sep(peval(K,c))
        gamma=sep(K[2]*(C[1]+one/3))
        def model(R):
            F=add(*(scale(Qx,peval(R,x)/sep(peval(K,x)*peval(Qx,x)))
                    for j,x in enumerate(old)
                    for Qx in (hull(old[:j]+old[j+1:]),)))
            U=u["quo"](sub(mul(K,F),R),Q)
            return F,U,sub(scale(mul(C,U),one/gamma),F)
        _,_,B=model(u["RT"](T))
        RX=[zero,zero]+[v/(j+2)for j,v in enumerate(K)]
        FX,_,BX=model(RX)
        ys=roots(B,112);out=[]
        for y in ys:
            QTy=mul(QT,[-y,one]);D=sep(M(QTy))
            w=M([zero]+QTy)/D
            sites=old+[T,y,w]
            for i,x in enumerate(sites):
                for z in sites[:i]:sep(x-z)
            def mass(j):
                return M(hull(sites[:j]+sites[j+1:]))
            lam=kc*mass(mask)
            px=y+peval(BX,y)
            for j in [l for l in range(3)if l!=mask]+[5]:
                z=sites[j];Dz=mass(j);V=Dz*peval(K,z)-lam
                delta=gamma*Dz*peval(Q,z)-peval(C,z)*V
                out.append(margin(z*V+y*delta-Dz*peval(RX,z)+lam*peval(FX,z)
                                  +px*((z-y-2)*delta-V)))
        return len(ys),out
    expected=(((4,2,12,12),(6,0,24,13),(6,1,22,8)),
              ((8,4,24,7),(6,0,24,9),(6,0,24,9)))
    expected_pen=(((6,2),(12,19),(12,4)),((16,7),(12,11),(12,11)))
    for comp in (False,True):
        clocks=([one],[zero,one],[4*one,-one] if comp else [-one,2*one])
        for mask,(nold,nneg,ncut,k) in enumerate(expected[comp]):
            i,j=[q for q in range(3)if q!=mask]
            x,y=clocks[i],clocks[j]
            first_T=[add(*(scale(power(x,j),v)for j,v in enumerate(R)))for R in basis]
            diff_T=[divided(R,x,y)for R in basis]
            # The degree-seven wedge coefficient is identically zero
            # when both evaluations move: the leading terms share R_4(T).
            cap=3 if mask else 6
            def wedge(i,j):
                w=sub(mul(first_T[i],diff_T[j]),mul(first_T[j],diff_T[i]))
                assert all(c.contains0()for c in w[cap+1:])
                return w[:cap+1]
            c10,c20,c21=wedge(1,0),wedge(2,0),wedge(2,1)
            F=sub(mul(c10,c21),mul(c20,c20));assert len(F)==2*cap+1
            abox=roots(F,120);assert len(abox)==nold
            lifts=neg=early=0;cuts=[]
            for a in abox:
                p,r=[[peval(f,a)for f in v]for v in (first_T,diff_T)]
                if margin(p[-1])<margin(r[-1]):p,r=r,p
                for T in roots(p,115):
                    if not peval(r,T).contains0():continue
                    lifts+=1
                    old=[peval(c,a)for c in clocks]
                    for l,x in enumerate(old):
                        sep(T-x)
                        for y in old[:l]:sep(x-y)
                    if comp:
                        K=[-one,2*one,-one/2];s=sep(peval(K,a))
                        C=[(5*s+2)/(3*s),-(s+2)/(3*s)]
                    else:
                        # The endpoint projection used none of these
                        # old defect divisors, even at K(b)=0.
                        for v in (a-1,a**3-7*a*a+10*a-2,a*a-4*a+2,4*a**3-24*a*a+39*a-17):
                            sep(v)
                        K,C=u["ap"]["old_data"](a)
                    for l in (i,j):sep(peval(C,old[l]))
                    Q=hull(old);QT=mul(Q,[-T,one])
                    if at_penultimate:
                        n,v=masked_penultimate(old,T,mask,K,C,Q,QT)
                        early+=n;cuts.extend(v)
                        continue
                    QmT=hull([old[i],old[j],T])
                    scalar=[M([zero]*l+QT)for l in range(3)]
                    VT=u["VT"](T);km=sep(peval(K,old[mask]))
                    for pen,rem in ((i,j),(j,i)):
                        tau,x=old[pen],old[rem]
                        v=peval(VT,x);kt=sep(peval(K,tau))
                        R=u["RT"](tau)
                        H=v*peval(R,tau)-peval(R,x)*peval(VT,tau)
                        QpT=hull([T]+[old[l]for l in range(3)if l!=pen])
                        row=[H*(kt*M([zero]*l+QpT)-km*M([zero]*l+QmT))
                             -v*kt*peval(QpT,tau)*tau**l for l in range(3)]
                        s0,s1,s2=scalar;r0,r1,r2=row
                        det=sep(s0*r1-s1*r0)
                        p0=(s1*r2-s2*r1)/det;p1=(s2*r0-s0*r2)/det
                        disc=p1*p1-4*p0
                        if disc.hi<0:neg+=1;continue
                        assert disc.lo>0
                        sq=Ball(isqrt(disc.lo*Ball.unit),isqrt(disc.hi*Ball.unit)+1)
                        a0,a1=(-p1-sq)/2,(-p1+sq)/2
                        lam=km*M(mul(QmT,[p0,p1,one]))
                        f=mu(K)
                        for y,z in ((a0,a1),(a1,a0)):
                            cuts.append(margin(M(mul(QT,[-z,one]))*peval(f,y)+lam*peval(C,y)))
            if at_penultimate:
                n,k0=expected_pen[comp][mask]
                assert (lifts,early,len(cuts))==(nold,n,3*n)
                assert min(cuts)>Ball.unit//(1<<k0)
                print(("Affine","Complementary")[comp],"fresh terminal / penultimate mask",mask,
                      ": old/T lifts, first-clock lifts and strict second rows:",lifts,early,len(cuts),flush=True)
                continue
            assert (lifts,neg,len(cuts))==(nold,nneg,ncut)
            assert min(cuts)>Ball.unit//(1<<k)
            print(("Affine","Complementary")[comp],"fresh terminal, mask",mask,
                  "old/T lifts, negative discriminants, strict first rows:",
                  lifts,neg,len(cuts),flush=True)


if __name__=="__main__" and argv[1:] in (["--fresh-terminal"],["--fresh-terminal-penultimate-mask"]):
    fresh_terminal_off_mask(at_penultimate=argv[1]=="--fresh-terminal-penultimate-mask")
    raise SystemExit

base = Path(__file__).resolve().parent
ap = run_path(str(base / "sdirk16-nonsparse-affine-old-pair.py"))
p = ap["p"]
Ball, one, zero, M, hull, mul, add, scale, peval, RT, mu, sep, margin, cover, square_root, K, C = (
    p[k] for k in ("Ball","one","zero","M","hull","mul","add","scale","peval",
                   "RT","mu","sep","margin","cover","square_root","K","C")
)
R0,R1,R2,VT,det=(p["prior"][k] for k in ("R0","R1","R2","VT","det"))
Rcoeff=(R0,R1,R2)

def ev(P,x):
    out=[P[-1]]
    for c in P[-2::-1]:
        out=add(mul(out,x),[c])
    return out

def candidates(affine,terminal,mask):
    old=[[one],[zero,one],[-one,2*one] if affine else [4*one,-one]]
    d=3-terminal-mask
    T0=old[terminal]
    D0=old[d]
    F=add(ev(R0,D0),mul(T0,ev(R1,D0)),mul(mul(T0,T0),ev(R2,D0)))
    for a in cover(F,110):
        nodes=[peval(q,a) for q in old]
        T=nodes[terminal]
        v=nodes[d]
        V=VT(T)
        u0,u1=sep(peval(V,T)),peval(V,v)
        # Both are permitted orientations; the second uses the terminal old d.
        for tau in cover([u0*peval(U,v)-u1*peval(U,T) for U in Rcoeff],105):
            yield nodes,tau,False
        yield nodes,v,True

def distinct(nodes):
    for i,x in enumerate(nodes):
        for y in nodes[:i]:
            sep(x-y)

def normalization(old,i,mask,extra,K,F,n):
    x,c=old[i],old[mask]
    H=hull([v for j,v in enumerate(old) if j!=i]+extra)
    G=hull([v for j,v in enumerate(old) if j!=mask]+extra)
    gx,gc=peval(K,x),peval(K,c)
    fx=peval(F,x)
    return [fx*(gc*M([zero]*j+G)-gx*M([zero]*j+H))+gx*peval(H,x)*x**j
            for j in range(n+1)]

def root_quotient(P,x):
    out=[P[-1]]
    for u in P[-2:0:-1]:
        out.append(u+x*out[-1])
    assert (P[0]+x*out[-1]).contains0()
    return out[::-1]

def cuts_for(affine,terminal,mask,old,tau,both_old):
    a,T,c=old[1],old[terminal],old[mask]
    if affine:
        K0,C0=ap["old_data"](a)
    else:
        s=sep(peval(K,a))
        u=C(zero,s)
        K0,C0=K,[u,C(one,s)-u]
    extra=[] if both_old else [tau]
    distinct(old+extra)
    for x in old:
        sep(peval(K0,x))
        sep(peval(C0,x))
    H=hull(old+extra)
    Hc=hull([x for i,x in enumerate(old) if i!=mask]+extra)
    n=3 if both_old else 2
    rows=[[M([zero]*j+H) for j in range(n+1)],
          normalization(old,terminal,mask,extra,K0,RT(T),n)]
    if both_old:
        V=VT(T)
        R=RT(tau)
        F=add(R,scale(V,-peval(R,T)/sep(peval(V,T))))
        rows.append(normalization(old,3-terminal-mask,mask,extra,K0,F,n))
    den=sep(det([u[:n] for u in rows]))
    P=[det([u[:j]+[-u[n]]+u[j+1:n] for u in rows])/den
       for j in range(n)]+[one]

    if both_old:
        yy=cover(P,110)
        derivative=[i*u for i,u in enumerate(P) if i]
        for y in yy:
            sep(peval(derivative,y))
        if len(yy)<3:
            return []
        assert len(yy)==3
    else:
        delta=P[1]*P[1]-4*P[0]
        if delta.hi<0:
            return []
        D=square_root(delta)
        yy=[(-P[1]-D)/2,(-P[1]+D)/2]
    distinct(old+extra+yy)
    lam=sep(M(mul(Hc,P)))*peval(K0,c)
    return [
        sep(M(mul(H,root_quotient(P,y))))*peval(mu(K0),y)+lam*peval(C0,y)
        for y in yy
    ]

def verify():
    expected=[[(36,0,72,8),(20,2,54,11)],[(46,3,86,14),(24,3,63,14)]]
    for affine in (False,True):
        count=[0,0]
        neg=[0,0]
        values=[[],[]]
        for t in range(3):
            for mask in range(3):
                if t==mask:
                    continue
                for old,tau,both in candidates(affine,t,mask):
                    count[both]+=1
                    vv=cuts_for(affine,t,mask,old,tau,both)
                    if not vv:
                        neg[both]+=1
                    values[both].extend(vv)
        for both,(nd,nneg,ncut,k) in enumerate(expected[affine]):
            assert (count[both],neg[both],len(values[both]))==(nd,nneg,ncut)
            assert min(map(margin,values[both]))>Ball.unit//(1<<k)
    print("Old terminal, lone mask off endpoints: 82 one-old and 44 both-old fibers; 275 first-row cuts.")

if __name__ == "__main__":
    verify()
