"""Check the complete nominal univariate factors and guard fibres."""
from projection_star import *
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hl-residual'))
from field_fmpq import Field
def projection(rear):
    R,masks=star(rear)
    ga=sum(masks.values(),[])
    base=[g for g in ga if not g.degrees()[2]]
    pure=[g for g in base if not g.degrees()[1]]
    P=R[0]
    A,B,C=[strip(P.resultant(s,'b'),base) for s in R[1:]]
    assert rear in ('A3','S')
    fs=A.factor()[1]
    schema={'S':[((8,3,0),1),((9,3,0),3)],'A3':[((27,9,0),1)]}
    assert [(x.degrees(),e) for x,e in fs]==schema[rear]
    expected={
      ('S',8):((144,168),[(4,4,1,[('forward_legendre',0,0)])]),
      ('S',9):((148,173),[(4,2,1,[('front',3,0)]),(4,5,1,[('forward_legendre',0,0)])]),
      ('A3',27):((600,944),[(2,2,0,[]),(4,22,3,[('forward_legendre',0,0)])])
    }
    for a,e in fs:
        print(rear,'branch of graph projection',a.degrees(),e,flush=True)
        t=monotonic()
        # We explicitly project each branch against both paid rows; no preprojection gcd.
        p0=strip(a.resultant(C,'a'),pure)
        p1=strip(a.resultant(B,'a'),pure)
        assert all([p0,p1])
        print('s projected H degrees',p0.total_degree(),p1.total_degree(),'time',monotonic()-t,flush=True)
        ff=p0.gcd(p1).factor()[1]
        print('H common factors',[(f.total_degree(),k) for f,k in ff],flush=True)
        degs,fields=expected[rear,a.degrees()[0]]
        assert (p0.total_degree(),p1.total_degree())==degs
        assert [(x.total_degree(),k) for x,k in ff]==[(d,k) for d,k,_,_ in fields]
        for (f,k),(_,_,want,guards) in zip(ff,fields,strict=True):
            K=Field(f)
            W=K.joint([K.trans(x) for x in [a,B,C]])
            bef=len(W)-1;rr=[]
            for name,gs in masks.items():
                for i,g in enumerate(gs):
                    if g.degrees()[2]:continue
                    e=len(W)-1
                    W=K.discard(W,K.trans(g))
                    if len(W)-1!=e:rr.append((name,i,len(W)-1))
                    if len(W)==1:break
                if len(W)==1:break
            print('w fibre gcd',bef,'after trims',len(W)-1,'mask',rr,flush=True)
            assert (bef,rr,len(W)-1)==(want,guards,0)
    print('front-star phase fully closed',rear,flush=True)


if __name__=='__main__':
    for rear in sys.argv[1:] or ('S','A3'):
        projection(rear)
