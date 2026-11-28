"""Complete one-variable lambda=1 chart, before any generic mixed projection."""
from itertools import combinations
from sympy import QQ
from sympy.polys.fields import field
F,u=field('u',QQ)
Z,O=F.zero,F.one
def k(x):return 1+2*x-x*x
def D(x):return -2+x+4*x*x-x**3
def N(x):return (1+4*x-4*x*x)*D(x)+4*x*x*(3*x-2)
def tap(ph,x):
    if ph=='S':
        f=k(x)/2
        return (f,f),[x,x-1,x-2,k(x)]
    return (k(x)/2,N(x)/(2*D(x))),[x,x-2,k(x),D(x),N(x),3*x-2]
def strip(P,g):
    for z in g:
        while P and (c:=P.gcd(z.numer)).degree()>0:P=P.exquo(c)
    return P
class Dead(Exception):pass
def frame(fc,arm):
    front,center=fc
    p=u;q=2*u if front=='A' else 2-u
    hh,r=({'r':(p+q,(p+q)/2),'p':(2*p,2*p-q),'q':(2*q,2*q-p)})[center]
    H=hh;h=H/2;m=1+h
    d=p-h if center!='p' else q-h
    v=H-r
    ts=2*v if arm=='A2' else v/2 if arm=='A3' else 2-v
    t=H-ts;tt=H-t
    G={}
    def add(name,rows):
        if any(not f for f in rows):raise Dead((name,[j for j,f in enumerate(rows) if not f]))
        assert all(strip(f.denom,sum(G.values(),[])).degree()==0 for f in rows),(name,rows)
        G[name]=rows
    add('clocks',[H,m]+[x-y for x,y in combinations([Z,H,p,q,r,t,tt],2)])
    (fp,fq),ag=tap(front,u);add('front',ag)
    (v1,v2),bg=tap('S' if arm=='S' else 'A',v/2 if arm=='A3' else v);add('rear',bg)
    fr,ft=(v2,v1) if arm=='A3' else (v1,v2)
    ab=6*m*m/7;be=3*m**4/35
    ll=lambda x:x**4-ab*x*x+be
    ld=ll(d);l0=ll(Z)
    add('Legendre_defect',[ld,l0])
    sig=(d*d-3*m*m/5)/ld
    add('affine_slope',[sig])
    eta=1/sig+ab-d*d
    add('paid_R',[h*h-eta])
    R=lambda x:(x*x-eta)/(2*(h*h-eta))
    x=t-h
    same=R(x)-ft
    add('C_radius',[x*x-h*h,ft])
    C2=(ll(x)/ft-2*ll(h))/(x*x-h*h)
    C=lambda x:2*ll(h)+C2*(x*x-h*h)
    obs=[(p-h,fp),(q-h,fq),(r-h,fr)]
    E=[ll(w)-f*C(w) for w,f in obs]
    B=[f*(f-R(w)) for w,f in obs]
    add('off_graph',B)
    eq=[same]+[E[i]*B[j]-E[j]*B[i] for i,j in combinations(range(3),2)]
    gs=sum(G.values(),[])
    assert all(strip(f.denom,gs).degree()==0 for f in eq)
    return [strip(f.numer,gs) for f in eq],G,(H,h,m,obs,ft,eta,R,C,sig)
def main():
    dead=set()
    active=set()
    for front in ['A','S']:
        for center in ['p','q','r']:
            for arm in ['A2','A3','S']:
                title=front+center+arm
                try:
                    eq,g,dat=frame((front,center),arm)
                except Dead as e:
                    assert e.args[0][0]=='clocks'
                    dead.add(title)
                    print(title,'impossible shape/guard',e,flush=True)
                    continue
                active.add(title)
                no=[x for x in eq if x]
                assert no
                aa, *ee=no
                for x in ee:aa=aa.gcd(x)
                print(title,'numerator degrees',[x.degree() if x else '-' for x in eq],
                      'common degree',aa.degree(),'remaining factors',[x.degree() for x,n in aa.factor_list()[1]],flush=True)
                assert aa.degree()==0
    assert dead=={'ApA2','ApA3','ApS','AqA2','ArA2','SpS','SqS','SrA2','SrS'}
    assert len(active)==9 and not dead & active
    print('complete equal-scale mixed-count chronology excluded in characteristic zero',flush=True)

if __name__=='__main__':main()
