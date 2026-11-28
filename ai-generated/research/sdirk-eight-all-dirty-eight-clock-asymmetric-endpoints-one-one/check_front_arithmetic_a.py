from root_k_core import *
from flint import nmod_poly
from sympy import primerange
from math import lcm,gcd
from functools import reduce

def fi(x,p):return pow(int(x)%p,-1,p)
def comp(d,p,h0,u0):
    return sum(int(c.numerator)*fi(c.denominator,p)*pow(h0,int(i),p)*pow(u0,int(j),p) for (i,j),c in d.items())%p
def prim(P):
    D=P.to_dict();z=lcm(*(int(c.denominator) for c in D.values()))
    d={i:z*int(c.numerator)//int(c.denominator) for i,c in D.items()};g=reduce(gcd,d.values())
    return {i:a//g for i,a in d.items()}
def modu(D,p,h0):
    a=[0]*(max(j for i,j in D)+1)
    for (i,j),c in D.items():a[j]=(a[j]+c*pow(h0,int(i),p))%p
    return nmod_poly(a,p)

def quotient_root(p,h0,u0,dat):
    T0,T1,C0,C1,K0,K1,A,lam=dat
    def cv(q):return comp(q.numer,p,h0,u0)*fi(comp(q.denom,p,h0,u0),p)%p
    rec=tuple(map(cv,(T0,T1,C0,C1)))
    t0,t1,c0,c1=rec
    if t1:z=-t0*fi(t1,p)%p
    elif c1:z=-c0*fi(c1,p)%p
    elif t0 or c0:return False,('affine rank zero with incompatible constant',)
    else:return True,('reduced f1 free',)
    if (t0+t1*z)%p or (c0+c1*z)%p:return False,('inconsistent affine f1',)
    def pol(P):return nmod_poly([cv(P.get((i,),Z)) for i in range(P.degree()+1)],p)
    K=pol(K0)+z*pol(K1);U=pol(Lc)-z*pol(L4(t))
    if K.degree()!=2 and U.degree()!=4:return True,('both d leading dropped',)
    g=K.gcd(U)
    if not g.degree():return False,('true d-root gcd unit',K.degree(),U.degree())
    return True,('possible d root',str(g),K.degree(),U.degree())

from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-all-dirty-eight-clock-asymmetric-endpoints-two-one'))
from phase_core import certificate
from check_visible_a import proved

def root_place(f,p,h0,u0,E,B):
    assert p in primerange(2,p+1)
    fp=nmod_poly([int(c.numerator)*fi(c.denominator,p)%p for c in f.coeffs()],p)
    assert fp.degree()==f.degree() and fp(h0)==0 and fp.derivative()(h0)!=0
    A,V=(modu(prim(Q),p,h0) for Q in (E,B))
    assert A.degree()==deg(E)[1] or V.degree()==deg(B)[1]
    assert A.gcd(V)==nmod_poly([-u0,1],p)
    return A.degree(),V.degree()

def run():
    ex={'A2':(309,[(1,1),(1,4),(4,4),(12,1)]),
        'A3':(311,[(11,1),(12,1),(24,1),(28,2),(208,1)]),
        'S':(216,[(1,2),(4,4),(8,1),(11,1),(12,1),(18,1),(149,1)])}
    for lr in ('A2','A3','S'):
        # True rear endpoint-U pivot and its complete exceptional branch.
        P,R,g0,_=pure(lr)
        base=tuple(fl(q.numer) for q in g0);bh=tuple(q for q in base if deg(q)[1]==0)
        B0,B1=(strip(fl(q.numer),base) for q in P)
        if lr!='A3':assert B0.is_constant()
        else:
            Hf=hp(strip(B0.resultant(B1,'u'),bh));assert Hf.degree()==28
            assert [(r.degree(),e) for r,e in Hf.factor()[1]]==[(28,1)]
            r0,=tuple(r for r,e in Hf.factor()[1]);p,h0,u0=17,11,10
            root_place(r0,p,h0,u0,B0,B1)
            def cv(q):return comp(q.numer,p,h0,u0)*fi(comp(q.denom,p,h0,u0),p)%p
            assert cv(R[0]) and cv(R[1])
            _,F,gg,_,_=setup(lr,1)
            assert all(comp(Q.to_dict(),p,h0,u0) for Q in gg)
            assert cv(F)
            print('A3 b-pivot loss: exact h degree 28 and alternate true place',p,h0,u0,'minor',cv(F),flush=True)
        W,D,gg,gh,dat=setup(lr)
        W,D=(strip(fl(q.numer),gg) for q in (W,D))
        HH=hp(strip(W.resultant(D,'u'),gh))
        assert HH.degree()==ex[lr][0]
        if lr=='A2':
            T0,T1,C0,C1,K0,K1,A,lam=dat
            E=root_k(K0,K1,T0,T1,gg);assert deg(E)==(107,75)
            P=hp(strip(W.resultant(E,'u'),gh));assert P.degree()==1657
            HH=HH.gcd(P);assert HH.degree()==33
            print('A2 additional true d-root projection',P.degree(),'common h degree',HH.degree(),flush=True)
        assert sorted((f.degree(),e) for f,e in HH.factor()[1])==ex[lr][1]
        for f,e in HH.factor()[1]:
            if f.degree() in (208,149):
                p,h0,u0=(19,1,6) if lr=='A3' else (29,12,2)
                ds=root_place(f,p,h0,u0,W,D)
                assert all(comp(Q.to_dict(),p,h0,u0) for Q in gg)
                ok,r=quotient_root(p,h0,u0,dat)
                assert not ok and r==('true d-root gcd unit',2,4)
                print('large exact h factor',f.degree(),'stable place',p,h0,u0,ds,'d-root gcd unit',flush=True)
                continue
            ans=certificate(f,[W,D],gg);assert ans[0] in proved,(lr,f,ans)
            print('rear phase',lr,'exact h factor',f.degree(),e,ans,flush=True)
    print('all arithmetic-front D/S (1,1) with rear seeing the front endpoint excluded')
if __name__=='__main__':run()
