"""Actual fifth: computed from literal predecessors, irrespective of residue pivots."""
from itertools import combinations,permutations
from flint import fq_default_poly_ctx


def det4(A,K):
    D=K(0)
    for p in permutations(range(4)):
        d=K((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)))
        for i in range(4):d*=A[i][p[i]]
        D+=d
    return D

def attempt(K,W,g,a,b,ha,hb,H4,x,c,r,s,As,S,Kpoly,t0,front):
    Y=W.gen(); z=K(0)
    F0=K(t0)
    m=z if front=='star' else (1+6*F0)/2
    assert ha==(a-1)/2 and hb==(b-1-m)/2
    assert b-a!=0 and ha!=0 and hb!=0 and As!=0 and g!=0
    V=S[5]
    assert V!=0
    q=g*s
    known=(g*a,g*b,c,x,q)
    D=None
    for cut in combinations(known,4):
        coef=[[S(v),v*S(v),v*v*S(v),Kpoly(v)] for v in cut]
        b0=[-v**3*S(v) for v in cut]
        d=det4(coef,K)
        if d==0:continue
        v=[]
        for j in range(4):
            T=[row[:j]+[p]+row[j+1:] for row,p in zip(coef,b0)]
            v.append(det4(T,K)/d)
        D=S*(Y**3+v[2]*Y**2+v[1]*Y+v[0])+v[3]*Kpoly
        break
    if D is None:return ('no cofactor pivot',)
    if any(D(v)!=0 for v in known):return ('ordinary reconstruction inconsistent',)
    pad=W(1)
    for v in known:pad*=Y-v
    missing,err=divmod(D,pad)
    assert not err and missing.degree()==3 and missing[3]==V
    H=H4
    h3=H[3]
    l4=lambda Z:70*Z**4-140*Z**3+90*Z**2-20*Z+1
    ell=lambda pa,pb:((b-Y)*pa/ha+(Y-a)*pb/hb)/(b-a)
    ellL=ell(l4(g*a),l4(g*b))
    ellA=ell(ha,hb+m*ha)
    ellT=ell(a**3+a-1-a**4/4,b**3+b-1-m+m*a**3-b**4/4)
    e2=(Y-a)*(Y-b)
    hs=H
    Ms=(Y-1-2*hs,Y*Y/2-Y-2*hs,Y**3/3-Y*Y-4*hs/3)
    aT=(b*Ms[0]-Ms[1])/(b-a); bT=Ms[0]-aT
    assert a*a*aT+b*b*bT==Ms[2]
    A4=hs+aT*ha+bT*hb
    T4=Y**3-Y**4/4+2*hs+aT*a**3+bT*b**3
    inputs=(l4(g*Y)-ellL*hs,A4-ellA*hs,T4-ellT*hs)
    out=[divmod(P,e2) for P in inputs]
    assert all(not w for _,w in out)
    D4,RA,RT=[p(s) for p,w in out]
    e3=e2*(Y-s)
    Ph=H-h3*e3
    Pc=Y**3-e3
    num=S(g*Y)
    den=As*(g*Y-r)
    Ms=(den*(Y-1)-2*num,den*(Y*Y/2-Y)-2*num,
        den*(Y**3/3-Y*Y)-4*num/3)
    a5=D4*((1-ellA)*num+sum(Ph[j]*Ms[j] for j in range(3)))-RA*(den*l4(g*Y)-ellL*num)
    t5=D4*(den*(Y**3-Y**4/4)+(2-ellT)*num+sum(Pc[j]*Ms[j] for j in range(3)))-RT*(den*l4(g*Y)-ellL*num)
    A5,am=divmod(a5,e3); T5,tm=divmod(t5,e3)
    if am or tm:return ('fourth chronology inconsistent',)
    dd=missing(g*Y).gcd(A5).gcd(T5)
    return ('degree5',dd.degree(),A5.degree(),T5.degree())
