"""Exact conditional two-control pencil on the optional constant D2 tie."""
from axes import scout, first_tree, scaled, o, ring
from itertools import combinations,permutations
from functools import reduce
from operator import mul

def state():
    T,N,ca,ims,h,d2=scout()
    G=T.G;Z=G.Z
    E,R=T.extra
    dlin=[T.dual(z,2)for z in T.coord]
    x,y=T.xx[-1],T.xx[-2]
    assert x and y and x!=y and T.w[-2]
    ll=2*(3*x-y)*(x-y)/(3*x*x)
    eta=x*(G.q(4,3)-ll)
    dn,h0=T.defect(T.N0,2),T.atr(T.N0,T.d)
    qt=[[d-ll*h for d,h in zip(v1,v2)]for v1,v2 in zip(dlin,T.hlin)]
    rhs=[ll*a+eta*b-c for a,b,c in zip(h0,T.d,dn)]
    E=E+qt;R=R+rhs
    aa=G.affine(E,R)
    assert aa[:2]==(37,37)
    print("Optional constant tie coefficient/augmented ranks",aa[:2],flush=True)
    hImage=[[G.dot(v,d)for v in T.hlin]for d in aa[3]]
    inds=[];vs=[]
    for i,v in enumerate(hImage):
        if o.rank(vs+[v])>len(vs):vs.append(v);inds.append(i)
    assert len(inds)==2
    # Use original two independent live affine raw h/w coordinates.
    sel=[];mat=[]
    for i in range(11,1,-1):
        v=[u[i]/T.w[i]for u in vs]
        if o.rank(mat+[v])>len(mat):mat.append(v);sel.append(i)
    assert len(sel)==2
    p=[aa[3][j]for j in inds]
    dirs=[]
    for j in range(2):
        cc=o.solve(mat,[G.O if i==j else G.Z for i in range(2)])
        dirs.append([cc[0]*u+cc[1]*v for u,v in zip(*p)])
    h0=T.atr(T.add(T.N0,aa[2]),T.d)
    cent=scaled(scaled(aa[2],dirs[0],-h0[sel[0]]/T.w[sel[0]]),dirs[1],-h0[sel[1]]/T.w[sel[1]])
    N0=T.add(T.N0,cent)
    H0=T.atr(N0,T.d)
    hn=[];nn=[]
    for u in dirs:
        v=T.add(T.N0,u)
        v=[[a-b for a,b in zip(x,y)]for x,y in zip(v,T.N0)]
        nn.append(v);hn.append(T.atr(v,T.d))
    assert all(H0[j]==Z for j in sel)
    assert [[v[j]/T.w[j]for j in sel]for v in hn]==[[G.O,Z],[Z,G.O]]
    pp=G.affine(E+T.hlin,[Z]*(len(R)+13))
    assert pp[0]==39 and len(pp[3])==6
    print("Optional tie raw h coordinates and fixed-h precise rank",sel,pp[0],flush=True)
    return T,E,R,N0,H0,dirs,nn,hn,pp[3],[ll,eta]

def calc(data):
    T,E,R,N0,H0,dirs,nn,hn,ker,_=data
    G=T.G
    P,s,t=ring("s,t",G.K)
    mon=[P.one,s,t]
    HH=[H0,*hn];NN=[N0,*nn]
    A=[];b=[]
    for z0 in T.rep[0]:
        Qm=[T.duald(z0,h)for h in HH]
        v=[T.act(n,z0)for n in NN]
        A.append([sum((u*G.dot(a,k)for u,a in zip(mon,Qm)),P.zero)for k in ker])
        b.append(-sum((mon[i]*mon[j]*G.dot(h,p)for i,h in enumerate(HH)
                       for j,p in enumerate(v)),P.zero))
    def det(W):
        n=len(W)
        return sum(((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))*
                   reduce(mul,[row[i]for i,row in zip(p,W)],P.one)for p in permutations(range(n))),P.zero)
    def eval(p,x,y):
        return sum((u*(x**i if i else G.O)*(y**j if j else G.O)for (i,j),u in p.items()),G.Z)
    rs=[];cs=[]
    allsz=[(G.Z,G.Z),(G.O,G.Z),(G.Z,G.O),(G.O,G.O),(-G.O,G.O)]
    best=0
    for i,(x0,y0)in enumerate(allsz):
        A0=[[eval(a,x0,y0)for a in row]for row in A]
        new=[];vals=[]
        for j,m in enumerate(zip(*A0)):
            if o.rank(vals+[m])>len(vals):new.append(j);vals.append(m)
        if len(new)<=best:continue
        best=len(new);cs=new;rs=[];v=[]
        for j,m in enumerate(zip(*vals)):
            if o.rank(v+[m])>len(v):rs.append(j);v.append(m)
    print("True generic action coefficient rank candidate",best,flush=True)
    outR=sorted(set(range(len(A)))-set(rs))
    outC=sorted(set(range(len(A[0])))-set(cs))
    assert best==len(rs)==2
    bd=det([[A[i][j]for j in cs]for i in rs])
    assert bd
    assert all(not det([[A[i][j]for j in cs+[v]]for i in rs+[u]])for u in outR for v in outC)
    csis=[det([[A[i][j]for j in cs]+[b[i]]for i in rs+[u]])for u in outR]
    q0=reduce(lambda x,y:x.gcd(y),csis,P.zero)
    deg=lambda x:max(map(sum,x))if x else -1
    print("Pivot, augmented degrees, common and pole overlap",
          deg(bd),list(map(deg,csis)),deg(q0),deg(q0.gcd(bd)),flush=True)
    assert [deg(bd),*map(deg,csis),deg(q0),deg(q0.gcd(bd))]==[2,3,3,2,2]
    reduced=[v.exquo(q0)for v in csis]
    assert all(deg(f)==1 for f in reduced)
    return bd,csis,reduced,eval

def specialize(data,x,y):
    T,E,R,N0,H0,dirs,nn,hn,ker,(ll,eta)=data
    G=T.G;Z=G.Z
    N=T.add(N0,[x*a+y*b for a,b in zip(*dirs)])
    h=T.atr(N,T.d)
    pp=[T.duald(z,h)for z in T.rep[0]]
    rr=[-G.dot(h,T.act(N,z))for z in T.rep[0]]
    S=G.affine(E+T.hlin+pp,[Z]*(len(E)+13)+rr,False)
    print("Specialized full undivided rank",S[:2],flush=True)
    assert S[:2]==(41,41) and S[2] is not None
    N=T.add(N,S[2])
    assert T.defect(N,1)==T.d and T.atr(N,T.d)==h
    d2=T.defect(N,2)
    assert d2==[ll*a+eta*b for a,b in zip(h,T.d)]
    g=T.atr(N,h)
    assert not any(G.dot(g,u)for u in T.P[0])
    assert not any(G.dot(T.atr(N,d2),u)for u in T.P[0])
    assert not first_tree(T,N)
    print("Both true next Z7 actions pass independently.",flush=True)
    return T,N

def run():
    d=state()
    bd,csis,c,value=calc(d)
    T=d[0]; G=T.G
    mat=[[w.get(k,G.Z)for k in [(1,0),(0,1)]]for w in c]
    assert len(mat)==2 and o.rank(mat)==2
    x,y=o.solve(mat,[-w.get((0,0),G.Z)for w in c])
    assert value(bd,x,y) and not any(value(p,x,y)for p in csis)
    print("The affine compatibility intersection has a nonzero action pivot.",flush=True)
    return specialize(d,x,y)

if __name__=="__main__":
    run()
