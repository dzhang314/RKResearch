"""Four actual new rows; one transmitting old contact, no stage deleted."""
from low import select,combine
from front import front,OLDIDX,integ,ev,I,card,mul,val,dot,pad,ar,nz,zr,Z,O
from itertools import combinations

def build(emit=False,choice=1):
    a,b,tap,ht=select()[choice]
    A,D,q,old,mu=front(extra=ht,tap=tap)
    d=old[-3]
    raw=[a,b,d,O]
    off=[a,b,O]
    nodes=old+off
    for u,v in combinations(nodes,2):nz(u-v)
    ws=[I(card(nodes,i))for i in range(12)]
    w,lam=ws[:9],ws[9:]
    split=ar("1/7")
    w[-3]-=split;lam=lam[:2]+[split,lam[2]]
    assert all(0 not in w for w in lam)
    for j in range(12):zr(dot(w,[u**j for u in old])+dot(lam,[u**j for u in raw])-1/ar(j+1))
    cards=[card(old,i)for i in range(9)]
    LP=[combine([m[i]for m in mu],cards)for i in range(6)]
    OC=[card(off,i)for i in range(3)]
    V=[];U=[]
    for i,p in enumerate(LP):
        vv=[I(mul(p,K))/s for K,s in zip(OC,[lam[0],lam[1],lam[-1]],strict=True)]
        vv=vv[:2]+[Z,vv[2]]
        if i<2:zr(vv[1])
        up=[v-val(p,u)for v,u in zip(vv,raw,strict=True)]
        zr(up[2])
        for j in range(4 if i<2 else 3):
            zr(dot(lam,[v*u**j for v,u in zip(up,raw,strict=True)])-
                sum(m[i]*c**j*w0 for m,c,w0 in zip(mu,old,w,strict=True)))
        V.append(vv);U.append(up)
    T=[O-u for u in raw]
    M=[[Z]*4 for j in range(4)]
    M[1][0]=T[0]**2/(2*nz(T[1]))
    M[2][1]=T[1]**2/(2*nz(T[2]))
    for i in range(3):M[3][i]=T[i]-sum(M[j][i]for j in range(3))
    B=[[s*lam[i]/lam[j] for i,s in enumerate(row)]for j,row in enumerate(M)]
    d1=[sum(lam[j]*T[j]*B[j][i]for j in range(4))-lam[i]*T[i]**2/2 for i in range(4)]
    d2=[sum(lam[j]*T[j]**2*B[j][i]for j in range(4))-lam[i]*T[i]**3/3 for i in range(4)]
    for i in range(4):
        zr(sum(lam[j]*B[j][i]for j in range(4))-lam[i]*T[i])
        zr(d1[i]+(lam[2]*T[2]**2/2 if i==2 else Z))
    assert 0 not in d1[2] and 0 not in B[2][1]
    for u in V[:2]:
        zr(dot(d2,u));zr(dot(B[2],u))
    for j,c in enumerate(raw):
        row=[u-sum(B[j][i]*val(p,raw[i])for i in range(j))+
             sum(U[k][j]*q[k][l]for k in range(6))
             for l,(u,p) in enumerate(zip(integ(D,c),zip(*D,strict=True),strict=True))]
        A.append(row+B[j][:j])
        zr(sum(A[-1])-c)
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(19)for j in range(i))
    weights=[Z]*15
    for i,ww in zip(OLDIDX,w,strict=True):weights[i]=ww
    weights+=lam
    if emit:
        print("19 strict distinct rows: physical 15+4, separate true e contact, no fold")
        print("raw clocks",*[u.str(18)for u in raw])
        print("all raw ordinary masses live",*[v.str(18)for v in lam])
        print("actual e adjoint defect",d1[2].str(18),"; true e tap from the second receiver",B[2][1].str(16))
        print("12 scalar moments; all original pure marks (4 low, 3 high per mode); two exact cost-three lower adjoints")
    return A,weights,(D,q,old,mu,raw,lam,V,U,B)
if __name__=="__main__":build(True)
