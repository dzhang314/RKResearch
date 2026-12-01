"""Original physical rooted conditions, independent of the high reduction."""
from fractions import Fraction
from higher import (arb,Z,O,nz,sm,dot,push,old,exact,fmpq_mat,reduced,build)
from scalar import q,necessary_rank
from inputs import span

def literal(D,R):
    N,(c,X,w,bold,d,h,D2)=R
    o=old()
    xo,_,Ao,decoder=o.named()
    s=arb(15).sqrt()
    cv=lambda x:sm(arb(q(str(v)))*s**i for i,v in enumerate(x.to_list()[::-1]))
    bf=[bold[0]]+[Z]*5+[bold[1]]+w
    cp=[cv(v)for v in xo]+c
    xp=[O-y for y in cp]
    pp=[]
    for j in range(7):
        p=decoder([o.O if i==j else o.Z for i in range(7)])
        pp.append([cv(p.get((k,),o.Z))for k in range(5)])
    rv=lambda p,x:sm(z*x**i for i,z in enumerate(p))
    E=[[rv(p,u)for u in c]for p in pp]
    A=[list(map(cv,a))for a in Ao]+[
        [sm(z*x**(i+1)/(i+1)for i,z in enumerate(p))-dot(n,g)for p,g in zip(pp,E)]+n
        for x,n in zip(c,N)]
    assert len(A)==len(cp)==20 and all(len(a)==i+1 for i,a in enumerate(A))
    assert all((sm(a)-x).contains(0)for x,a in zip(cp,A))
    assert bf[7]==bf[8]==Z and bf[9]==O and bf[-1]==-O
    assert (cp[9]-cp[-1]).contains(0) and (cp[10]-cp[14]).contains(0)
    assert all(nz(bf[i])for i in [0,6,*range(9,20)])
    assert all(a==Z for row in N[:2] for a in row)
    for m in range(7):
        Dr=[v-wi*xi**(m+1)/(m+1)for v,wi,xi in
            zip(push(N,[wi*xi**m for wi,xi in zip(w,X)]),w,X)]
        vv=[sm(bf[k]*xp[k]**m*A[k][i]for k in range(i,20))-bf[i]*xp[i]**(m+1)/(m+1)
            for i in range(20)]
        assert all((a+b).contains(0)for a,b in zip(vv[:7],[dot(e,Dr)for e in E]))
        assert all((a-b).contains(0)for a,b in zip(vv[7:],Dr))
        if m<=2:assert all((a-b).contains(0)for a,b in zip(Dr,([Z]*13,d,D2)[m]))
    trees,size=o.trees(12)
    assert sum(map(len,trees[:12]))==3047 and len(trees[12])==4766
    vals={():[O]*20};act={():cp};num={():Fraction(1)}
    first=None;count=0
    for i in range(1,13):
        for t in trees[i]:
            if t:
                z=[O]*20;s=Fraction(1)
                for u in t:
                    if u not in act:act[u]=[dot(a,vals[u])for a in A]
                    z=[a*b for a,b in zip(z,act[u])]
                    s*=num[u]/size[u]
                vals[t],num[t]=z,s
            target=arb(q(num[t].numerator,i*num[t].denominator))
            err=dot(bf,vals[t])-target
            if i<=11:assert err.contains(0)
            if i==12 and nz(err):
                count+=1
                if first is None:first=(t,err)
    assert first
    assert first[0]==((),(),(),tuple([()]*7))
    assert arb(q(1363,10**9))<first[1]<arb(q(1364,10**9))
    for t in trees[7]:
        for i in range(7):
            tgt=arb(q(num[t].numerator,7*(8+i)*num[t].denominator))
            assert (dot(bf,[a*x**i for a,x in zip(act[t],cp)])-tgt).contains(0)
    print("Actual physical 20 rows, seven defect lifts, 3047 rooted checks through eleven and 336 retained higher reads.",flush=True)
    print("Strict size-twelve failure: 1363/10^9 < b(c^3 A(c^7)) - 1/96 < 1364/10^9;",
          "separated failures",count,flush=True)

if __name__=="__main__":
    span()
    D=exact();necessary_rank(D)
    R=reduced(D)
    literal(D,build(D,R))
