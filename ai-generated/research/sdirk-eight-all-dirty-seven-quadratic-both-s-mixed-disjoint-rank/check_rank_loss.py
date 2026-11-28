from projection_mixed import *
sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hl-residual'))
from field_fmpq import Field
PROFILE={('A','A2'):[602],('A','A3'):[299],('A','S'):[299,266],
         ('S','A2'):[144,200],('S','A3'):[72,200],('S','S'):[72,56]}
def projection(front,rear):
    g,m=frame(front,rear,'lost')
    gs=sum(m.values(),[])
    pure=[x for x in gs if not x.degrees()[1]]
    A0,A1,A2,A3=g
    assert A1
    B=strip(A1.resultant(A0,'a'),pure)
    assert B.total_degree()==(197 if front=='A' else 48)
    raw=[]
    for x in (A2,A3):
        if not x:continue
        bb=strip(A1.resultant(x,'a'),pure)
        if not bb:continue
        raw.append(bb.total_degree())
        B=B.gcd(bb)
        if B.is_constant():break
    print(front,rear,'other res degrees',raw,'H factors',[(f.total_degree(),e) for f,e in B.factor()[1]],flush=True)
    assert raw==PROFILE[front,rear]
    fs=B.factor()[1]
    if front=='S':
        assert fs==[(ip((H**4-12*H**3+64*H*H-128*H-64).n),12)]
    elif rear=='S':
        assert fs==[(ip((H-2).n),2)]
    else:
        assert not fs
    for f,e in fs:
        K=Field(f)
        G=K.joint([K.trans(x) for x in g]);assert G
        p=len(G)-1
        DD=[]
        for key,mx in m.items():
            for i,x in enumerate(mx):
                d=len(G)-1
                G=K.discard(G,K.trans(x))
                if len(G)-1!=d:DD.append((key,i,len(G)-1))
                if len(G)==1:break
            if len(G)==1:break
        print(front,rear,'H degree',f.total_degree(),e,'gcd',p,'after',len(G)-1,'rejected',DD,flush=True)
        assert len(G)==1 and (p,DD)==((0,[]) if front=='S' else (1,[('front',5,0)]))
if __name__=='__main__':
    for front in ('A','S'):
        for rear in ('A2','A3','S'):
            projection(front,rear)
