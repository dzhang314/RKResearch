"""Independent literal original-tree census of the real endpoint tableau."""
from fractions import Fraction
from physical12 import build,old,arb,q,Z,O,dot,sm,live
from inputs import span

def literal(data):
    N,c,X,w,bw,Dj=data
    o=old();co,_,A0,D=o.named()
    s=arb(15).sqrt()
    cv=lambda v:sm(arb(q(str(a)))*s**i for i,a in enumerate(v.to_list()[::-1]))
    cp=[cv(v)for v in co]+c
    xp=[O-v for v in cp]
    b=[bw[0]]+[Z]*5+[bw[1]]+w
    card=[]
    for i in range(7):
        p=D([o.O if i==j else o.Z for j in range(7)])
        card.append([cv(p.get((k,),o.Z))for k in range(5)])
    E=[[sm(v*x**j for j,v in enumerate(p))for x in c]for p in card]
    A=[list(map(cv,v))for v in A0]+[[sm(v*x**(j+1)/(j+1)for j,v in enumerate(p))-dot(n,e)
                           for p,e in zip(card,E)]+n for x,n in zip(c,N)]
    assert len(A)==len(b)==20 and all(len(a)==i+1 for i,a in enumerate(A))
    assert all((sm(a)-x).contains(0)for x,a in zip(cp,A))
    assert all(live(b[i])for i in [0,6,*range(9,20)])
    assert cp[-1]==O and cp[-2]==Z and b[7]==b[8]==Z
    for p,d in enumerate(Dj):
        v=[sm(b[i]*xp[i]**p*A[i][j]for i in range(j,20))-b[j]*xp[j]**(p+1)/(p+1)
           for j in range(20)]
        assert all((a+dot(e,d)).contains(0)for a,e in zip(v[:7],E))
        assert all((a-s).contains(0)for a,s in zip(v[7:],d))
    by,size=o.trees(13)
    assert sum(map(len,by[:13]))==7813 and len(by[13])==12486
    phi={():[O]*20};prod={():Fraction(1)};av={():cp}
    judg=None;count=0
    for i in range(1,14):
        for t in by[i]:
            if t:
                v=[O]*20;nu=Fraction(1)
                for e in t:
                    if e not in av:av[e]=[dot(row,phi[e])for row in A]
                    v=[a*x for a,x in zip(v,av[e])]
                    nu*=prod[e]/size[e]
                phi[t],prod[t]=v,nu
            ex=arb(q(prod[t].numerator,i*prod[t].denominator))
            diff=dot(b,phi[t])-ex
            if i<=12:assert diff.contains(0),(i,t,diff)
            if i==13 and live(diff):
                count+=1
                if judg is None:judg=(t,diff)
    assert judg and judg[0]==((),(),(),(),tuple([()]*7))
    assert arb(q(5668,10**9))<judg[1]<arb(q(5669,10**9))
    for t in by[7]:
        for p in range(7):
            ex=arb(q(prod[t].numerator,7*(8+p)*prod[t].denominator))
            assert (dot(b,[v*x**p for v,x in zip(av[t],cp)])-ex).contains(0)
    print("Original 20 physical rows, seven defect lifts, all 7813 rooted inputs through twelve and 336 retained higher reads.",flush=True)
    print("Strict order13 failure: 5668/10^9 < b(c^4 A(c^7)) - 1/104 < 5669/10^9; separated failures",count,flush=True)

if __name__=="__main__":
    span()
    literal(build())
