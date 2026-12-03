"""Gauss-nodal old ingress for a genuinely degree-five raw adjoint; ascending coefficients."""
from algebra import *
def dv(poly,one):
    n=len(poly)
    ans=[one*0]*(n-1);p=poly[:]
    for i in range(n-2,-1,-1):
        ans[i]=-p[i+1]
        p[i]-=ans[i]
    return ans,p[0]
def cardinal(v,i,one):
    w=poly(v[:i]+v[i+1:],one)
    return sc(w,one/val(w,v[i]))
def eval_basis(v,m,one):
    w=[one*0]
    for i,c in enumerate(m):w=add(w,sc(cardinal(v,i,one),c))
    return w
def guards(theta):
    F=(12*theta*theta-45*theta+40)/(15*(theta-2)**2)
    B=2/theta;q=theta*F;omega=q**3*(3*q*q-15*q+20)/16
    return F,B,q,omega
def init(clocks):
    rho,u,x,y,h=cs=clocks
    one=rho*0+1;zero=rho*0;T=[one,-one]
    J5=poly(list(cs),one);J5p=derivative(J5)
    XT=[zero,one,-one]
    gauss=[I(mul(XT,cardinal(cs,i,one)),one)for i in range(5)]
    K5=poly([zero,rho,u,x,y],one);K6=mul(K5,[-h,one])
    Lh=sc(add(primitive(K5),sc(K6,-one/6))[:-1],one/val(K5,h))
    p2=poly([zero,one,u/rho],one)
    Ps=[[zero]*i+p2 for i in range(3)]
    P=[[rho*I(p,c/rho)for p in Ps]for c in cs[:4]]
    Pt=list(map(list,zip(*P[:3],strict=True)))
    HL=[val(Lh,c)for c in clocks]
    Fx,Fy=[[val(p,c/rho)for p in Ps]for c in clocks[2:4]]
    return dict(cs=cs,T=T,one=one,zero=zero,J5=J5,J5p=J5p,gauss=gauss,K5=K5,K6=K6,Lh=Lh,
                P= P,Pt=Pt,HL=HL,Fx=Fx,Fy=Fy,p2=p2,Ps=Ps)
def paid(D,Lam):
    rho,u,x,y,h=cs=D["cs"];P=D["P"];Pt=D["Pt"];H=D["HL"]
    v=solve3(Pt,Lam)
    M=[v[i]/((c-y)*(c-h))for i,c in enumerate(cs[:3])]
    U0=-dot(M,H[:3]);U1=-dot(M,[c*a for c,a in zip(cs[:3],H[:3],strict=True)])
    My=(h*U0-U1)/((h-y)*H[3]); Mh=(U1-y*U0)/((h-y)*H[4])
    g=[My*(y-h)*P[3][k]+sum(m*(c-h)*v[k]for m,c,v in zip(M,cs[:3],P[:3],strict=True))for k in range(3)]
    return det3([Lam,g,D["Fx"]]),M+[My,Mh]
def lam_rows(theta,s,one):
    z=theta*0;Xa=[z,one]
    m=[40*one,-45*one,12*one]
    return [
        sc(mul([z,z,-2*one,one],[-600*s+8400,-3300*s-21850,10475*s+22470,-11160*s-11430,
                                    5715*s+2880,-1440*s-288,144*s]),-3*one/2),
        sc(mul(mul([z,-2*one,one],m),[200,-105*s-305,155*s+150,-75*s-24,12*s]),-3*one),
        sc(mul(mul(m,m),[-60,30*s+55,-27*s-12,6*s]),-one),
    ]
def theta_gate(D):
    rho,u,x,y,h=D["cs"]; O=D["one"];Z=D["zero"]
    G=lam_rows(Z,u/rho,O)
    gg=[Z]
    for i in range(3):
        v=G[i]
        for j in range(3):
            A=[Z]*3;A[j]=O
            # Independently extract the second determinant row from the linear paid map.
            H=D["HL"]; P=D["P"]
            m=paid(D,A)[1]
            d=m[3]*(y-h)*P[3][(i+1)%3]+sum(m[k]*(c-h)*p[(i+1)%3]for k,(c,p)in enumerate(zip(D["cs"][:3],P[:3],strict=True)))
            e=m[3]*(y-h)*P[3][(i+2)%3]+sum(m[k]*(c-h)*p[(i+2)%3]for k,(c,p)in enumerate(zip(D["cs"][:3],P[:3],strict=True)))
            gg=add(gg,sc(mul(v,G[j]),d*D["Fx"][(i+2)%3]-e*D["Fx"][(i+1)%3]))
    return gg
def quartic(D,M):
    cs=D["cs"];O=D["one"]
    qvals=[m*c/w for m,c,w in zip(M,cs,D["gauss"],strict=True)]
    Q=eval_basis(cs,qvals,O)
    v=Q[-1]
    return sc(Q,O/v),sc(M,O/v),v
