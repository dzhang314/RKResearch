"""Exact input guards in the degree-eight clock field; coprimality of all remaining original row equations at one good place."""
import itertools,runpy
from math import prod
from collections import Counter
from pathlib import Path
from flint import fmpq_poly
from flint.types._gr import gr_nf_ctx,gr_gr_poly_ctx
s2=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-twelve-two-mixed-exclusion/check.py'))
A=s2['A'];s=A['s'];p=s['p'];X=s2['X'];one=0*X+1
G={7,8,9};extra={10,11};ct=Counter()
K=gr_nf_ctx.new(fmpq_poly([30625,0,-2689500,0,3314190,0,-1197900,0,131769]))
R=gr_gr_poly_ctx.new(K);Y=R.gen();basis=K.gen();rp=[Y**i for i in range(30)]
def lift(v):
    a=K(0)
    for h in v.to_dict().get((0,),s['K'].zero).to_list():
        a=a*basis+K(int(h.numerator))/K(int(h.denominator))
    return R(a)
def at_most(P,n):
    if n<0:return P.is_zero()
    return R.euclidean_divrem(P,rp[n+1])[0].is_zero()
def certified_crop(D,ge,gs,es):
    exact=None
    for i,g in enumerate(gs):
        if g.degree()<1:continue
        while True:
            f=D.gcd(g);n=f.degree()
            if n<1:break
            if exact is None:exact=ge()
            h=exact.gcd(es[i])
            # The genuine gcd is monic. Equality below certifies its degree **and** leading coefficient.
            assert at_most(h-rp[n],n-1)
            D//=f;exact=R.divexact(exact,h);ct['exact_divisions']+=1
    return D
def unit(h):return bool(h) and at_most(h,0)
def exact_boundary(dx,ce,le,pe,guards,J,dd,Dmin):
    # A bad leading coefficient can send a true root to infinity at the chosen place.
    # This whole exceptional test is therefore carried out in K[X].
    for T in itertools.permutations(J):
        if not T[0]:continue
        n=s['inlet'](*[le[j] for j in T],*[pe[j] for j in T])
        g=dx.gcd(n)
        if unit(g):ct['boundary_inlet']+=1;continue
        for v in dd-set(J):
            if len(Dmin|set(J)|{v})>6:continue
            h=g.gcd(four(ce,[le[k] for k in (*T,v)]));assert h
            for q in [*guards,*[pe[j] for j in (*J,v)]]:
                while not unit(h):
                    d=h.gcd(q)
                    if unit(d):break
                    h=R.divexact(h,d)
            assert unit(h)
            ct['boundary_matrix']+=1
def four(P,xx):
    return A['four_at'](xx,[s2['amp'](P,x) for x in xx],[s2['clean'](P,x)*x*x for x in xx])
def moments(l,mix,S):
    return [sum((5,8,5)[g-7]*prod(l[g]-l[i] for i in mix)*l[g]**k for g in S) for k in range(3)]
def first(ti,ui):
    t,u=s['roots'][ti],s['roots'][ui];ell=[*s['fixed'],*s['gauss'](t),1-u*s['half']]
    base=[int(s['red'](z)[0]) for z in ell];l=[*[one*b for b in base],X];le=[*map(lift,ell),Y]
    assert len(set(base))==11
    XC=[X-b for b in base];XCE=[Y-z for z in le[:-1]]
    sums={}
    for J in itertools.combinations(range(12),3):
        g,s1,s2c=(l[i] for i in J);ge,a,b=(le[i] for i in J)
        ss=[g+s1+s2c,g*s1+s1*s2c+s2c*g,g*s1*s2c];st=[e.degree() for e in ss]
        for r,j in zip((ge+a+b,ge*a+a*b+b*ge,ge*a*b),st):assert at_most(r,j)
        sums[J]=(ss,st)
    for mix in itertools.combinations(range(12),3):
        M=set(mix)
        if len(M-G)<2:continue
        for sz in (2,3):
            for S in itertools.combinations(sorted(G-M),sz):
                Dmin=M|set(S);Dmax=Dmin|extra if len(Dmin)==5 else Dmin
                mayclean=(G|extra)-set(S)
                if len(mayclean)<2:continue
                H=moments(l,M,S);HE=moments(le,M,S)
                for w in mayclean:
                    C=s['cross']([6*one,4*l[w],3*l[w]*l[w]],H)
                    CE=s['cross']([R(6),4*le[w],3*le[w]*le[w]],HE)
                    cd=[c.degree() for c in C]
                    assert all(at_most(r,d) for r,d in zip(CE,cd))
                    assert C[0] and C[0].gcd(C[1]).gcd(C[2]).degree()==0;ct['rank_two']+=1
                    P=[s2['amp'](C,v) for v in l];PE=[s2['amp'](CE,v) for v in le]
                    guards=[*XC,C[0],*[P[j] for j in sorted(Dmin)]]
                    eguards=[*XCE,CE[0],*[PE[j] for j in sorted(Dmin)]]
                    assert all(guards)
                    dd=Dmax if w in M else Dmax-{w}
                    for J in itertools.combinations(sorted(dd),3):
                        if 11 not in (*J,w) or len(Dmin|set(J))>6:continue
                        D=s2['seed'](C,[l[j] for j in J]);_,st=sums[J]
                        d0,d1,d2=[d if d>=0 else -1000 for d in cd];h,i,k=[d if d>=0 else -1000 for d in st]
                        cap=max(h+2*d0+d2,i+d0+d1+d2,k+d0+2*d2,k+2*d1+d2,2*d0+d1)
                        if D.degree()!=cap:
                            dx=s2['seed'](CE,[le[j] for j in J])
                            if not D or not at_most(dx,D.degree()):
                                exact_boundary(dx,CE,le,PE,eguards,J,dd,Dmin);ct['boundary']+=1;continue
                            ct['degree_check']+=1
                        assert D,('seed_zero',ti,ui,mix,S,w,J)
                        n=certified_crop(D,lambda:s2['seed'](CE,[le[j] for j in J]),[*guards,*[P[j] for j in J]],[*eguards,*[PE[j] for j in J]])
                        ct['fourth_seed']+=1
                        if n.degree()<=0:continue
                        for T in itertools.permutations(J):
                            if not T[0]:continue
                            h=n.gcd(s['inlet'](*[l[j] for j in T],*[P[j] for j in T]));ct['inlet']+=1
                            if h.degree()<=0:continue
                            for v in dd-set(J):
                                if len(Dmin|set(J)|{v})>6:continue
                                q=h.gcd(four(C,[l[k] for k in (*T,v)]));ct['four']+=1
                                assert q.degree()==0,(ti,ui,mix,S,w,J,T,v,q)
def main():
    for ti in range(5):
        for ui in range(5):first(ti,ui)
    assert ct==dict(rank_two=31200,fourth_seed=368799,inlet=2105494,exact_divisions=133285,
                    four=150,boundary_inlet=6,boundary=1,degree_check=2),ct
    print('31,200 original donor/first-clean pairs have full rank, including all exceptional candidate abscissae.')
    print('368,799 integral fourth-dirty determinants; 133,285 polynomial factors divided only after exact number-field certification.')
    print('2,105,494 first-three inlets and 150 final four-point matrices tested; the single bad-leading case excludes directly over the number field in six orders.')
    print('All 25 fixed donor/half-index pairs excluded: no multidirty twelve-clock tableau in the stated minimal-donor chart.')
if __name__=='__main__':main()
