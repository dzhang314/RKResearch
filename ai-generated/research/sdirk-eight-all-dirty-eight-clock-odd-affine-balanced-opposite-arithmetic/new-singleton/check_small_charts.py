#!/usr/bin/env python3
"""Exact trace-rank loss and (5,3) new singleton factor, all coefficient fields."""
from chart import *
from itertools import combinations
from flint import nmod_poly
from sympy import QQ, Poly, isprime, symbols
from sympy.polys.rings import ring

def rv(q,p):
    return int(q.numerator)*pow(int(q.denominator),-1,p)%p

def red(n,p,sub,slot):
    dd=n.to_dict()
    xx=[0]*(1+max((I[slot] for I in dd),default=0))
    for I,co in dd.items():
        w=rv(co,p)
        for i,t in sub:w=w*pow(t,int(I[i]),p)%p
        xx[I[slot]]=(xx[I[slot]]+w)%p
    return nmod_poly(xx,p)

def good_place(f,p,hs,us,fU,gU,vrows,nominal_both=False):
    assert isprime(p)
    pf=nmod_poly([rv(q,p) for q in f.coeffs()],p)
    assert pf.degree()==f.degree() and pf(hs)==0 and pf.derivative()(hs)!=0
    hu=[(0,hs)]
    uf,ug=red(fU,p,hu,1),red(gU,p,hu,1)
    same_f=uf.degree()==fU.degrees()[1]
    same_g=ug.degree()==gU.degrees()[1]
    assert same_f or same_g
    assert not nominal_both or (same_f and same_g)
    assert uf.gcd(ug)==nmod_poly([-us,1],p)
    hv=[*hu,(1,us)]
    # Degree stability of G makes every actual v integral; no modular guard is deleted.
    gg=red(G,p,hv,2)
    assert gg.degree()==G.degrees()[2]
    print('good simple place; exact h-degree',f.degree(),'p,h,u',p,hs,us,
          'u degrees',uf.degree(),ug.degree(),'v graph',gg.degree(),flush=True)
    for r in vrows:
        gg=gg.gcd(red(r,p,hv,2))
    assert gg==1

trace_h=hpoly(strip(Hd.resultant(Hn,'u'),(h,m,L,A,Dtr)))
assert trace_h.degree()==62 and [(q.degree(),e) for q,e in trace_h.factor()[1]]==[(62,1)]
mins=tuple(strip(a0*b1-a1*b0,gd) for (a0,a1),(b0,b1) in combinations(rear_affine,2))
assert [deg(q) for q in mins]==[(16,12,10),(16,12,13),(16,12,12)]
good_place(trace_h,19,14,13,Hd,Hn,mins,True)

# FS forces the forbidden first-label fourth root. Remove it exactly, not by assuming
# all roots on FS are forbidden, then retain the complete finite residual projection.
assert exquo(hor(FO,2,-h),FS) and exquo(hor(SN,2,-h),FS)
AA=exquo(FO-hor(FO,2,-h),s+h)
BB=exquo(SN-hor(SN,2,-h),s+h)
H=strip(AA.resultant(BB,'s'),(*base,HD))
assert deg(H)==(35,29,0)
Hs=hpoly(strip(FS.resultant(H,'u'),(h,m,L,A,Dtr)))
assert Hs.degree()==201
hfac=Hs.factor()[1]
assert [(q.degree(),e) for q,e in hfac]==[(103,1),(7,2),(12,2),(3,4),(12,4)]
for f,e in hfac:
    de=f.degree()
    if de in (103,7):
        p,hs,us={103:(19,1,16),7:(13,3,11)}[de]
        good_place(f,p,hs,us,FS,H,[*rear_regular,*rear_nodal])
        continue
    Hsym=symbols('H')
    K=QQ.alg_field_from_poly(Poly(sum(Hsym**i*QQ.to_sympy(QQ.convert(f[i]))
        for i in range(len(f))),Hsym,domain=QQ))
    UR,uu=ring('uu',K)
    eta=K.unit
    hp=[eta**i for i in range(1+max(deg(q)[0] for q in (FS,H,*base,HD)))]
    def exact_u(q):
        dd={}
        for (i,j,k),a in q.to_dict().items():
            assert k==0
            dd[j,]=dd.get((j,),K.zero)+K.convert(QQ.convert(a))*hp[i]
        return UR.from_dict({j:a for j,a in dd.items() if a})
    gg=exact_u(FS).gcd(exact_u(H))
    assert gg.degree()==1
    idx=18 if (de,e)==(12,2) else 8
    assert gg.gcd(exact_u(base[idx])).degree()==1
    print('exact h fibre',de,e,'forces true guard zero:',('coprimality' if idx==18 else 'C(u)'),flush=True)
print('trace zero-slope and low regular (5,3) factor excluded over all characteristic-zero fields')
