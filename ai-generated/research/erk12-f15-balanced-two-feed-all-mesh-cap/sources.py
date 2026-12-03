"""Intrinsic size-seven source rank of the fixed eleven-row bank."""
from itertools import combinations
from dep import read,ar,Z,O,I,val,mul,nodal,dot,zr,nz,rank,extend,update,read_open
from dep import graft,multi,phi_stage,phi_vec,size,density,key,e,intD,det

def head():
    (s,rho,x,ee),G=read()
    y=G["y"]
    A,D8=read_open()
    p=nodal([Z,Z,O,O,s,G["sig_release"]])
    p=[(j+1)*v for j,v in enumerate(p[1:])]
    p=[v/nz(val(p,s))for v in p]
    A.append(intD(D8,s))
    q0=[-v for v in e(D8,s)]+[O]
    D9=update(extend(D8,9)+[[Z]*9],p,q0)
    f,g=G["H"]; vx,vy=G["ex"],G["ey"]
    den=nz(det(vx,vy))
    hx=[(vy[1]*u-vy[0]*v)/den for u,v in zip(f,g,strict=True)]
    hy=[(-vx[1]*u+vx[0]*v)/den for u,v in zip(f,g,strict=True)]
    qx=[-v for v in e(D9,x)]+[O,Z]
    qy=[-v for v in e(D9,y)]+[Z,O]
    A.extend([intD(D9,x),[u+G["tap"]*v for u,v in zip(intD(D9,y)+[Z],qx[:-1],strict=True)]])
    D11=update(update(extend(D9,11),hx,qx),hy,qy)
    D11=[[v/rho**j for v in row]for j,row in enumerate(D11)]
    A=[[rho*v for v in row]for row in A]
    nodes=[Z]+G["old"][1:5]
    J5=[-O/132,5*O/33,-10*O/11,25*O/11,-5*O/2,O]
    XJ5=[Z]+J5
    vals=[[rho*I(hx,t)-(j==3)*rho*G["tap"],rho*I(hy,t)]
          for j,t in enumerate((O,s,x,y))]
    L=[]
    for j in range(2):
        c,d=nodes[1:3]
        u,v=[vals[i][j]/nz(val(XJ5,s0))for i,s0 in enumerate((c,d))]
        d1=(v-u)/nz(d-c)
        p=mul(XJ5,[u-c*d1,d1])
        for c,r in zip(nodes[1:],vals,strict=True):zr(val(p,c)-r[j])
        L.append(p)
    assert 0 not in det(L[0][6:8],L[1][6:8])
    return A,D11,(qx,qy),nodes,L

def replay(label,gen,phi):
    A,D,Q,nodes,L=head()
    phi=phi(A);T=gen(7)
    rows=[]
    for n in range(1,7):
        for t in T[n]:
            v=phi(t)
            p=[dot(r,v)for r in D]
            q=[dot(r,v)for r in Q]
            for j,x in enumerate(p):zr(x-(O*n/density(t) if j==n-1 else Z))
            if n<=5:
                for x in q:zr(x)
            else:rows.append(q)
    assert rank(rows)==2
    safe=[]
    for t in T[7]:
        if any(size(u)>5 for u in t):continue
        p=[-dot(r,phi(t))for r in D]+[O*7/density(t)]
        for s in nodes:zr(val(p,s))
        safe.append((key(t),p[-2:]))
    assert len(safe)==28
    g,h=next((g,h)for g,h in combinations(sorted(safe),2)if 0 not in det(g[1],h[1]))
    v=nz(det(g[1],h[1]))
    third=[]
    for t in T[6]:
        q=[dot(r,phi(t))for r in Q]
        third.append((key((t,)),-dot([p[7]for p in L],q)))
    t,u=next((t,u)for t,u in sorted(third)if 0 not in u)
    print(label,"safe 28, rank-two coefficient minor",g[0],h[0],v.str(16))
    print(label,"full grade-seven third mode at true unary",t,u.str(16))

if __name__=="__main__":
    replay("graft + scalar",graft,phi_stage)
    replay("multisets + vectors",multi,phi_vec)
