
#!/usr/bin/env python3
"""Masked terminal after a fresh, then old, live row: complementary family."""
from fractions import Fraction as Fr
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
p = run_path(str(base / "sdirk16-nonsparse-complementary-old-pair.py"))
Ball, one, zero, peval, cover, sep, margin, K0, C = (
    p[k] for k in ("Ball", "one", "zero", "peval", "cover", "sep", "margin", "K", "C"))
R0, R1, R2, VT, det = (p["prior"][k] for k in ("R0", "R1", "R2", "VT", "det"))

def mul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, u in enumerate(p):
        for j, v in enumerate(q):
            out[i+j] += u*v
    return out

def sc(p, c): return [c*u for u in p]

def ap(*rows):
    return [sum(r[j] for r in rows if j < len(r)) for j in range(max(map(len,rows)))]

def sb(p,q): return ap(p,sc(q,-1))

def ev(p,t):
    out=p[-1]
    for r in p[-2::-1]:
        out=ap(mul(out,t),r)
    return out

def bracket(a, R, y=None):
    """Return s F(a) and s W_y/V_y; works for scalar or polynomial inputs."""
    unit=one if isinstance(a[0],Ball) else Fr(1)
    half=unit/2
    if y is None:
        y=ap([unit/3],sc(a,2*unit/3))
    r=mul(a,sb([4],a))
    s=ap([-unit],sc(r,half))
    H=sb(mul(sb([5],y),s),sc(sb(y,[1]),2))
    rs=ap(*R)
    R0,R1,R2,R3,R4=R
    f0=ap(R0,mul(r,ap(R3,sc(R4,5),rs)))
    f1=sb(sb(sb(R1,sc(rs,4)),mul(ap(r,[4]),R3)),mul(ap(sc(r,4),[20]),R4))
    f2=ap(R2,sc(R3,5),mul(sb([21],r),R4),rs)
    f=[f0,f1,f2]
    u1=sb(sc(f2,-half),mul(s,R4))
    u0=sb(sc(ap(f1,f2),-half),mul(s,ap(R3,sc(R4,5))))
    return ev(f,a), sb(mul(H,ev([u0,u1],y)),ev(f,y))

def quo_monic(P,Q):
    P=list(P)
    while len(P)>1 and P[-1]==0:P.pop()
    out=[0]*(len(P)-len(Q)+1)
    for j in range(len(out)-1,-1,-1):
        u=P[j+len(Q)-1];out[j]=u
        for i,v in enumerate(Q):P[i+j]-=u*v
    assert not any(P)
    return out

def basis():
    a=[Fr(0),Fr(1)]; y=[Fr(1,3),Fr(2,3)]
    r=mul(a,sb([4],a))
    s=ap([-1],sc(r,Fr(1,2)))
    H=sb(mul(sb([5],a),s),sc(sb(a,[1]),2))
    h=sc(s,3)
    G=ap(h,mul(sb(sb(a,y),[2]),H))
    cuts=[]
    for j in range(5):
        f,B=bracket(a,[[Fr(int(j==i))] for i in range(5)])
        src=quo_monic(ap(mul(G,B),mul(h,f)),[2,-4,1])
        assert len(src)==7
        cuts.append(src)
    return cuts

def as_ball(v):return Ball.fromval(v.numerator)/v.denominator

def project(t, cuts):
    T=[one] if t==0 else [4*one,-one]
    rs=[ap([u],sc(T,v),sc(mul(T,T),w)) for u,v,w in zip(R0,R1,R2)]
    return ap(*(mul(r,c)for r,c in zip(rs,cuts)))

def val(a,R,y=None):
    return bracket([a],[[u] for u in R],None if y is None else [y])[1][0]

def sylvester(P,Q):
    return det([P[::-1]+[zero],[zero]+P[::-1],Q[::-1]+[zero],[zero]+Q[::-1]])

def mask_for_frame(a,T,d,y=None):
    V=VT(T)
    vA=peval(V,a)
    vB=val(a,V,y)
    polD=[vA*peval(R,d)-peval(R,a)*peval(V,d)for R in (R0,R1,R2)]
    polB=[vA*val(a,R,y)-peval(R,a)*vB for R in (R0,R1,R2)]
    return peval(polB,d),sylvester(polD,polB)

def run():
    cuts=[list(map(as_ball,p)) for p in basis()]
    all_values=[]
    for t in (0,2):
        roots=cover(project(t,cuts),120)
        assert len(roots)==(6 if t==0 else 8)
        nn=[]
        for a in roots:
            old=[one,a,4*one-a]
            y=(2*a+1)/3
            T=old[t]
            d=old[2-t]
            for i,u in enumerate(old+[y]):
                for v in (old+[y])[:i]:sep(u-v)
            s=sep(peval(K0,a))
            sep(C(a,s))
            sep(C(y,s))
            nn.append(mask_for_frame(a,T,d,y))
        all_values.extend(nn)
    assert len(all_values)==14
    assert min(margin(u) for u,v in all_values)>512*Ball.unit
    assert min(margin(v) for u,v in all_values)>(1<<38)*Ball.unit
    print("Complementary masked terminal after a non-old first and old second: "
          "6+8 old frames; 14 old-orientation and 14 quadratic endpoint cuts.")

if __name__=="__main__":run()
