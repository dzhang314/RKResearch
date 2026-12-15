#!/usr/bin/env python3
"""Old terminal and one mask off the final two live labels."""
from pathlib import Path
from runpy import run_path

assert __debug__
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
