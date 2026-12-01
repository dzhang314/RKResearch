"""Actual old decoder and moving low inputs, in exact Q(sqrt(15))."""
from fractions import Fraction
from physical import old

def span():
    o=old()
    K,Z,O,X=o.K,o.Z,o.O,o.X
    co,_,A,D=o.named()
    B=X*(X-1)
    ch=(o.q(1,5),o.q(2,5))
    sig=[B*(X**j-o.q(6,(j+2)*(j+3)))for j in range(1,4)]
    vc=lambda s:[s.get((j,),Z)for j in range(8)]
    basis=list(map(vc,sig))
    assert o.rank(basis)==3
    trees,size=o.trees(9)
    p={():Fraction(1)}
    v={():[O]*7}
    hv={():[O]*2}
    coeff=[]
    for i in range(1,10):
        for t in trees[i]:
            if t:
                u=[O]*7
                a=[O]*2
                r=Fraction(1)
                for w in t:
                    f=D(v[w])
                    u=[z*o.dot(row,v[w])for z,row in zip(u,A)]
                    a=[z*o.J(f,x)for z,x in zip(a,ch)]
                    r*=p[w]/size[w]
                v[t]=u;hv[t]=a;p[t]=r
            f=X**(i-1)*K.convert(p[t])
            pol=f-D(v[t])
            if i<=5:assert not pol and hv[t]==[o.val(f,x)for x in ch]
            if i<=6:assert o.rank([*basis,vc(pol)])==3
            if i<=7:
                assert v[t][0]==o.val(f,Z) and v[t][-1]==o.val(f,O)
                d,e=divmod(pol,B)
                assert not e and d.degree()<=i-3
                coeff.append([d.get((j,),Z)for j in range(5)]+[h-o.val(f,c)for h,c in zip(hv[t],ch)])
            if i in (8,9) and t==tuple([()]*(i-1)):
                d,e=divmod(pol,B)
                assert not e and d.degree()==i-3 and d.get((i-3,),Z)==O
    assert len(coeff)==85 and o.rank(coeff)==7
    print("Exact old decoder: through-five purity, three size-six restores, and actual Z7 coefficient rank 7 from 85 inputs.",flush=True)
