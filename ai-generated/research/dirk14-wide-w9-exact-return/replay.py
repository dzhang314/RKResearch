#!/usr/bin/env python3
"""All 80 original physical reads for the exact zero-self wider-W9 return."""
from fieldshape import setup,gates
from flint import arb as B,ctx

def physical(K,theta,old_y,old_h,Hstar,root):
    P,X,Z,I,q,J,ev,hull,fit=setup(K)
    def lin(W,rhs):
        M=[list(w)+[b]for w,b in zip(W,rhs)]
        for c in range(len(M)):
            k=next(i for i in range(c,len(M))if M[i][c])
            M[k],M[c]=M[c],M[k]
            s=M[c][c]
            M[c]=[t/s for t in M[c]]
            for j,w in enumerate(M):
                if j!=c:
                    M[j]=[x-w[c]*u for x,u in zip(w,M[c])]
        return [t[-1]for t in M]
    scale=I/theta
    proper=[scale*x for x in old_y]
    r,u,z,v,w=proper
    amp=r**3/(36*(r-I))/old_h[0]
    hr,hu,hz,hv,hw=[amp*h for h in old_h]
    H8=2*amp*Hstar
    Y=[Z,I,*proper,I]
    HH=[Z,Z,hr,hu,hz,hv,hw,H8]
    G=[Z,q(1,6),Z,Z,Z,Z,Z,q(-1,6)]
    assert len(set(Y[:-1]))==7 and all(HH[2:]) and Y[-1]==Y[1]==I
    assert hu==-u**3*(2*r-u)/(36*(r-I)*(r-2*u))
    lam=3*(r-I)*(r-2)
    pw=lambda Y,j:[x**j if j else I for x in Y]
    dot=lambda a,b:sum((p*q for p,q in zip(a,b)),Z)
    sv=lambda n,d,rhs:lin([pw(Y[:n],j)for j in range(d)],rhs)
    row=[[Z],[q(1,2),q(1,2)],
        sv(3,3,[r,r*r/2,r**3/3]),sv(4,4,[u,u*u/2,u**3/3,u**4/4+lam*hu])]
    row.append(lin([pw(Y[:5],j)for j in range(4)]+[G[:5]], [z,z*z/2,z**3/3,z**4/4+lam*hz,hz]))
    P4=fit(Y[2:5],[(dot(row[j],pw(Y,4))-Y[j]**5/5)/HH[j]for j in range(2,5)])
    Q=fit(Y[2:5],[dot(row[j],HH)/HH[j]for j in range(2,5)])
    row.append(lin([pw(Y[:6],j)for j in range(5)]+[G[:6]],
          [v,v*v/2,v**3/3,v**4/4+lam*hv,v**5/5+ev(P4,v)*hv,hv]))
    assert dot(row[-1],HH)==hv*ev(Q,v)
    C=fit(Y[2:6],[(dot(row[j],pw(Y,5))-Y[j]**6/6)/HH[j]for j in range(2,6)])
    R,S=[fit(Y[2:6],[dot(row[j],[x**k*h for x,h in zip(Y,HH)])/HH[j]for j in range(2,6)])
         for k in (1,2)]
    assert P4.degree()==Q.degree()==2 and S.degree()==3
    def Ts(P,x):
        return lam*P.get((3,),Z)+ev(P4,x)*P.get((4,),Z)+ev(C,x)*P.get((5,),Z)
    def Tr(P):
        return 6*((ev(P,Z)+ev(P,I))/2-ev(J(P),I))
    def target(j):
        x,g,h=Y[j],G[j],HH[j]
        return [x**(l+1)/(l+1)+g*Tr(X**l)+h*Ts(X**l,x) for l in range(6)]+[
            g/2+h,h*ev(Q,x),h*ev(R,x),h*ev(S,x)]
    W=[pw(Y[:7],j)for j in range(6)]+[G[:7]]
    row.append(lin(W,target(6)[:7]))
    row.append(lin(W,target(7)[:7])+[Z])
    assert [len(a)for a in row]==list(range(1,9)) and row[6][-1] and not row[7][-1]
    features=[pw(Y,j)for j in range(6)]+[G]+[[h*(x**k if k else I) for x,h in zip(Y,HH)]for k in range(3)]
    for j,a in enumerate(row):
        assert [dot(a,t)for t in features]==target(j)
    ctx.dps=110
    v=B(str(root[0])).union(B(str(root[1])))
    def cast(d):
        a=B(0)
        for t in d.to_list():
            a=a*v+B(str(t))
        return a
    assert B("1.6002")<cast(scale)<B("1.6003")
    assert B("-.2427")<cast(H8)<B("-.2426")
    assert B(".164")<cast(row[6][-1])<B(".165")
    a=list(map(cast,Y[:-1]))
    assert all(abs(x-y)>B(".029")for i,x in enumerate(a)for y in a[:i])
    print("Moved genuine scale in (1.6002,1.6003), live unequal repeat height, and all actual label gaps >.029.")
    print("All 80 original physical scalar and marked reads in the degree-nine field; exact zero eighth self and live seventh self.")
    return K,Y,HH,G,row,(lam,P4,Q,C,R,S),root
def proof():
    return physical(*gates())
if __name__=="__main__":
    proof()
