#!/usr/bin/env python3
"""Try proving the last reciprocal row is universally redundant."""
from sympy import QQ
from sympy.polys.rings import ring
from itertools import product
from reciprocal import coeffV,omega

F,c,R,t=ring("c,R,t",QQ)
Xdom=F.to_domain().poly_ring('y')
Y=Xdom.gens[0]
C=Xdom.ring.ground_new
def cv(n):return F.ground_new(QQ(n))
def I(p,j=0):
    return sum((v*QQ(1,i+j+1) for (i,),v in p.items()),F.zero)
def det(M):
    a,b,c=M
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def vadd(u,v,a=1):return tuple(x+a*y for x,y in zip(u,v))
def field_check():
    w=omega(c);D=1+c*w
    B=Y*(Y-1)*(Y-C(c))
    V=sum((C(z)*Y**i for i,z in enumerate(coeffV(c))),Xdom.zero)
    E=[I(B*(Y-1)*V,j) for j in range(4)]
    assert E[:3]==[-(D+1-c)/840,c*(c-1)/840,c*c*(c-1)/840]
    P=Y*Y-C(c)*Y+C(t)*(1+C(w)*Y)
    A=[]
    Rw=[]
    for i in range(4):
        T=Y**i
        z=(Y-C(R))*T
        b0,b1,b2,b3=[I(B*z,j)for j in range(4)]
        A.append((b2-c*b1,c*(c-1)*b0+(D+1-c)*b1))
        Psi=B*T*P
        m0,m1=I(Psi),I(Psi,1)
        k=t*(b1-c*b0)
        u=m0*R*c*c-2*k*c
        v=m0*(-R*c-c*c)+m1*c+(2+c)*k
        q=-m1*R*c*c+k*c*c
        p0=V.get((0,),F.zero)
        HP=(Y-1)*(Y-C(c))*P*((V if i==0 else Xdom.zero)-C(p0)*T)
        a1=(-I(HP,1),I(HP),I(HP,2))
        s=B*(C(b1)*V-C(E[1])*T)*P
        a2=(I(s,1),-I(s),b1*E[3]-E[1]*b3-I(s,2))
        Rw.append(((u,v,q),a1,a2))
    delta=A[0][0]*A[1][1]-A[1][0]*A[0][1]
    assert delta
    def basis(i):
        a=[F.zero]*4
        a[0]=A[1][0]*A[i][1]-A[1][1]*A[i][0]
        a[1]=A[0][1]*A[i][0]-A[0][0]*A[i][1]
        a[i]=delta
        for j in range(2):assert sum((x*z[j]for x,z in zip(a,A)),F.zero)==0
        return a
    def combine(a):
        return [[sum((x*u[j][k] for x,u in zip(a,Rw)),F.zero)for k in range(3)]for j in range(3)]
    L,M=map(combine,(basis(2),basis(3)))
    print("cut determinant term count and c,R degrees",len(delta),delta.degrees(),flush=True)
    for x,y in ((1,0),(0,1),(1,1),(1,-1)):
        N=[[x*u+y*v for u,v in zip(r,s)]for r,s in zip(L,M)]
        p=det(N)
        print("exact test [basis2:basis3]",(x,y),"terms",len(p),flush=True)
        if p:
            print("degrees",p.degrees(),"first nonzero coefficient",p.LM,p.LC,flush=True)
            return False
    D_y=42*Y**4-84*Y**3+56*Y*Y-14*Y+1
    assert all(I(Y*(1-Y)*D_y,j)==0 for j in range(4))
    print("first four weighted Jacobi moments exactly zero",flush=True)
    return True
if __name__=="__main__":
    assert field_check()
