"""Five literal raw rows with the actually paid one-column lower actuator."""
from physical import front,I,card,nz,zero,pad
from formula import val,mul,nodal,det,dot,Js
from bound import read,ar,Z,O
from itertools import combinations
def s2(r,s,w):
    d=nz(det(r,s))
    return [(w[0]*s[1]-r[1]*w[1])/d,(r[0]*w[1]-w[0]*s[0])/d]
def build(emit=False,b0=".88",mass="1/7"):
    A,D,q,old,mu=front()
    _,g=read()
    a=g["a"];b=ar(b0);e=old[-2]
    W=[Z,O,-O];J4=Js(O)[0];Xi=I(mul(W,mul(J4,J4)));xi=g["alpha"]*Xi
    KN=nodal(old+[a,b,O])
    c=(xi+I([Z]+KN))/nz(I(KN))
    off=[a,b,c,O];raw=off[:3]+[e,O]
    nodes=old+off
    for s,t in combinations(nodes,2):nz(s-t)
    sw=[I(card(nodes,i))for i in range(12)]
    b0=sw[:8];l=sw[8:]
    m=ar(mass)
    b0[-2]-=m
    l=l[:3]+[m,l[3]]
    for v in l:nz(v)
    for j in range(13):
        zero(dot(b0,[s**j for s in old])+dot(l,[c**j for c in raw])-O/(j+1)-(xi if j==12 else 0))
    orig=[card(old,i)for i in range(8)]
    L=[[sum(v[j]*p[k]for v,p in zip(mu,orig,strict=True))for k in range(8)]
       for j in range(5)]
    true=[g["Q"],g["Qv"]]
    V0=[]
    for j,p in enumerate(true,1):
        v=Z if j==1 else I(mul(W,p))/nz((O-a)*l[0])
        V0.append([v,Z,Z,Z,(I([Z]+p)-l[0]*v)/l[4]])
    V=[]
    for j in range(2):
        V.append([s2([g["Ex"][0],g["Ey"][0]],[g["Ex"][1],g["Ey"][1]],k)[j] for k in zip(*V0,strict=True)])
    for p in L[2:]:
        v=[I(mul(p,card(off,i)))/l[i+(i==3)]for i in range(4)]
        V.append(v[:3]+[Z,v[3]])
    U=[[t-val(p,s)for t,s in zip(v,raw,strict=True)]for p,v in zip(L,V,strict=True)]
    for j in range(5):
        for m in range(6 if j<=1 else 4):
            zero(dot(l,[s**m*v for s,v in zip(raw,U[j],strict=True)])-
                 sum(b*s**m*v[j]for b,s,v in zip(b0,old,mu,strict=True)))
        zero(U[j][3])
    T=[O-s for s in raw];M=[[Z]*5 for _ in range(5)]
    M[3][2]=T[2]**2/(2*nz(T[3]))
    M[3][1]=T[1]**2/(2*T[3])
    M[1][0],M[2][0]=s2([T[1],T[2]],[T[1]**2,T[2]**2],[T[0]**2/2,T[0]**3/3])
    for i in range(4):M[4][i]=T[i]-sum(row[i]for row in M[:4])
    B=[[v*l[i]/l[j]for i,v in enumerate(row)]for j,row in enumerate(M)]
    d=[Z]*3+[-l[3]*T[3]**2/2,Z]
    ed=[sum(l[j]*T[j]**2*B[j][i]for j in range(5))-l[i]*T[i]**3/3 for i in range(5)]
    for i in range(5):
        zero(sum(l[j]*B[j][i]for j in range(5))-l[i]*T[i])
        zero(sum(l[j]*T[j]*B[j][i]for j in range(5))-l[i]*T[i]**2/2-d[i])
    for v in V[:2]:
        zero(dot(ed,v));zero(d[3]*dot(B[3],v))
        assert v[1]==v[2]==v[3]==Z
    for i,s in enumerate(raw):
        r=[I(p,s)-sum(B[i][j]*val(p,raw[j])for j in range(i))+sum(U[k][i]*t[m]for k,t in enumerate(q))
           for m,p in enumerate(zip(*D,strict=True))]
        A.append(r+B[i][:i])
        zero(sum(A[-1])-s)
    w=[Z]*14
    for i,s in zip((0,7,8,9,10,11,12,13),b0,strict=True):w[i]=s
    w+=l
    assert [len(row)for row in A]==list(range(19))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))for i in range(19)for j in range(i))
    if emit:
        print("12 exact scalar moments and actual degree-twelve offset; all 19 distinct strict physical rows")
        print("nonterminal actual lower response supported only at a; true raw e one-point second")
        print("offsite clocks",*[s.str(20)for s in off[:3]])
    return A,w,(D,q,old,mu,raw,l,V,U,B)
if __name__=="__main__":build(True)
