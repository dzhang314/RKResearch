"""Exact polynomial operations and the original three moving raw gates."""
from math import prod

def val(a,x):
    z=0
    for v in reversed(a):z=z*x+v
    return z
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,u in enumerate(b):c[i+j]+=u*v
    return c
def add(a,b):
    n=max(len(a),len(b))
    return [(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(n)]
def nodal(a):
    x=[1]
    for u in a:x=mul(x,[-u,1])
    return x
def I(a,x):
    return sum(b*x**(i+1)/(i+1)for i,b in enumerate(a))
def dot(a,b):
    return sum(u*v for u,v in zip(a,b,strict=True))
def det(A):
    if len(A)==1:return A[0][0]
    return sum((-1)**j*v*det([r[:j]+r[j+1:]for r in A[1:]])
               for j,v in enumerate(A[0]))
def solve(A,b):
    d=det(A)
    return [det([a[:j]+[t]+a[j+1:]for a,t in zip(A,b,strict=True)])/d for j in range(len(b))]
def dernodes(a,i):
    return prod(a[i]-v for j,v in enumerate(a)if i!=j)
def card(a,i):
    return [v/dernodes(a,i)for v in nodal(a[:i]+a[i+1:])]
def J(o):
    return [-o/132,5*o/33,-10*o/11,25*o/11,-5*o/2,o]

def calculate(x,y,c0,c1,full=False):
    o=x*0+1
    z=o*0
    h=o/2
    s=4*o/5
    H0=nodal([z,o,s,2*o/3])
    H1=mul(H0,[2*o/3,o])
    q=add([(-29059*o/704)*a for a in H0],[(62955*o/1408)*a for a in H1])
    qp=J(o)
    tap=(I(q,y)+y*val(qp,y))/val(q,x)
    old=[z,o,s,x,y,h]
    bad=old[1:5]
    Ms=[I(H0,c)-(i==3)*tap*val(H0,x)for i,c in enumerate(bad)]
    L0=nodal(old[:5])
    denH=I(L0,h)
    aa=I([0]+L0,h)/denH
    P3=mul(L0,[-aa,o])
    P3v=val(P3,h)
    Mt=[I(P3,c)/P3v for c in bad]
    before=[c0,c1,287*o/500,81*o/200]
    K=nodal(old)
    KN=mul(K,nodal(before))
    Dn=I(KN,o)
    r=I([0]+KN,o)/Dn
    off=before+[r]
    evs=old+off
    masses=[I(card(evs,j),o)for j in range(11)]
    w=masses[6:]
    active=off+[o]
    def row(U):
        H=[dot(masses[1:5],[b*val(card(active,i),c)for b,c in zip(U,bad,strict=True)])/w[i]for i in range(5)]
        lev=[[val(card(old,j),c)for j in range(1,5)]for c in off]
        f0=[a+dot(l,U)for a,l in zip(H,lev,strict=True)]
        f1=[c*a+dot(l,[b*cc for b,cc in zip(U,bad,strict=True)])
                     for a,l,c in zip(H,lev,off,strict=True)]
        return f0,f1
    F0,F1=row(Ms)
    Ft,_=row(Mt)
    t=[2*(1-c)for c in off]
    a,b=t[4],t[3]
    va=a*a/2
    vb=b*b*(3*a-2*b)/(2*a)
    den=[val(K,c)*dernodes(off,i)for i,c in enumerate(off)]
    A=w[4]*den[4]*va
    B=w[3]*den[3]*vb
    aff=[B+(A-B)*(c-off[3])/(off[4]-off[3])for c in off]
    quad=[(c-off[3])*(c-off[4])for c in off]
    p0=[v/d for v,d in zip(F0,den,strict=True)]
    etaP=dot(p0,quad)
    eta=-dot(p0,aff)/etaP
    vv=[(u+eta*z0)/d/m for u,z0,d,m in zip(aff,quad,den,w,strict=True)]
    qv=[a*b for a,b in zip(w,vv,strict=True)]
    G1=dot(F1,qv)
    Gt=dot(Ft,qv)
    A7=[[m*val(K,c)for m,c in zip(w,off,strict=True)], [m*v for m,v in zip(w,F0,strict=True)]]
    L7=[v[:2]for v in A7]
    C2=[[b,a],[b*b,a*a]]
    kap=1-2*a/3
    xb=(b*b/2-vb)/a
    xc=solve(C2,[t[2]**2/2-vv[2],t[2]**3/3+(kap-1)*vv[2]])
    Wtail=[dot(vv[3:],xc),va*xb,z]
    Stail=[dot([b**3,a**3],xc)+vv[2]-t[2]**4/4,a**3*xb+vb-b**4/4,va-a**4/4]
    targetW=solve(L7,[-dot(a[2:],Wtail)for a in A7])
    targetS=solve(L7,[-dot(a[2:],Stail)for a in A7])
    t1=t[1]
    C1=[t[2:],[a*a for a in t[2:]],vv[2:]]
    tps=solve(C1,[t1*t1/2-vv[1],t1**3/3+(kap-1)*vv[1],targetW[1]])
    G2=dot([u**3 for u in t[2:]],tps)+vv[1]-t1**4/4-targetS[1]
    gate=[71403*x**3-98319*x*x+33716*x-80,G1,G2,Gt]
    if not full:return gate
    C0=[t[1:],[a*a for a in t[1:]],vv[1:],[a**3 for a in t[1:]]]
    t0=t[0]
    q0=solve(C0,[t0*t0/2-vv[0],t0**3/3+(kap-1)*vv[0],targetW[0],targetS[0]+t0**4/4-vv[0]])
    M=[[z]*7 for i in range(7)]
    for i,u in enumerate(vv):M[5][i]=u
    M[4][3]=xb
    M[3][2],M[4][2]=xc
    M[2][1],M[3][1],M[4][1]=tps
    M[1][0],M[2][0],M[3][0],M[4][0]=q0
    for i,u in enumerate(t+[o]):
        M[6][i]=u-sum(M[j][i]for j in range(i+1,6))
    return gate,dict(old=old,off=off,pure=None,mu3=Mt,mub=Ms,h0=H0,h1=H1,tap=tap,poly3=P3,
                    P3v=P3v,denH=denH,oldsafe=L0,masses=masses,Dn=Dn,etaP=etaP,
                    D0=det(C0),D1=det(C1),D2=det(C2),det7=det(L7),a=a,b=b,va=va,vb=vb,
                    third_y=val(q,x),q=q,source0=F0,source1=F1,sourcet=Ft,
                    M=M,t=t,v=vv,ket=kap,targetW=targetW,targetS=targetS)
