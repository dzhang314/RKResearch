"""Original physical low entrance equations, without discovery normalizations."""
ORDER=(0,1,3,2)
def val(p,x):
    u=0
    for x0 in reversed(p):u=u*x+x0
    return u
def I(p,x):
    return sum(u*x**(j+1)/(j+1)for j,u in enumerate(p))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c
def nodal(a):
    p=[1]
    for u in a:p=mul(p,[-u,1])
    return p
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def d3(A):
    a,b,c=A
    return a[0]*det(b[1:],c[1:])-a[1]*det([b[0],b[2]],[c[0],c[2]])+a[2]*det(b[:2],c[:2])
def solve3(M,r):
    d=d3(M)
    return [d3([row[:j]+[r[i]]+row[j+1:] for i,row in enumerate(M)])/d for j in range(3)]
def quo(p,r):
    q=[p[-1]]*(len(p)-1)
    for j in range(len(q)-2,-1,-1):q[j]=p[j+1]+r*q[j+1]
    return q,p[0]+r*q[0]
def Js(o):
    return [[o/42,-o/3,4*o/3,-2*o,o],
            [-o/132,5*o/33,-10*o/11,25*o/11,-5*o/2,o],
            [o/429,-9*o/143,75*o/143,-25*o/13,45*o/13,-3*o,o]]
def gates(E,d,th,z0,a,*rs,extra=False):
    o=E*0+1
    W=100*E**4-460*E**3+819*E**2-672*E+210
    be=-5*(540*E**5-2753*E**4+5660*E**3-5850*E**2+3000*E-600)/(18*W)
    ga=25*(E-1)**4*(15*E**2-24*E+10)/(7*W)
    L0=[5*o/126,-10*o/21,5*o/3,-20*o/9,o]
    L1=[-4*o/35,6*o/7,-12*o/7,o,0]
    L2=[3*o/10,-6*o/5,o,0,0]
    L=[u+be*v+ga*w for u,v,w in zip(L0,L1,L2,strict=True)]
    h,e,z=d,d*E,d*z0
    J=Js(o)
    b4,b5=[[val(p,c)for p in J[:2]]for c in [e,z]]
    q0,q1=[-val(J[2],c)for c in [e,z]]
    dd=det(b4,b5)
    g4=(q0*b5[1]-b4[1]*q1)/dd
    g5=(b4[0]*q1-q0*b5[0])/dd
    P=[u+g4*v+g5*w for u,v,w in zip(J[-1],J[0]+[0,0],J[1]+[0],strict=True)]
    Pv,ar=quo(P,a)
    Target=lambda s:[s*val(P,s),s*val(Pv,s)]
    tt,uu,xx,yy=[d*rs[j]for j in ORDER]
    K3=nodal([0,tt,uu])
    basis=[[0]*j+K3 for j in range(3)]
    M=[[I(b,s)for b in basis]for s in [tt,uu,xx]]
    T=[Target(s)for s in [tt,uu,xx]]
    C=[solve3(M,[t[i]for t in T])for i in (0,1)]
    Ex=[dot([val(f,xx)for f in basis],v)for v in C]
    Ey=[dot([val(f,yy)for f in basis],v)for v in C]
    residual=[dot([I(f,yy)for f in basis],v)-Target(yy)[i]for i,v in enumerate(C)]
    A0=(12*th**2-45*th+40)/(15*(th-2)**2)
    B0=2/th
    v0=th*A0;w0=v0**3*(3*v0*v0-15*v0+20)/16
    La=[val(p,tt*A0)-w0*val(p,tt*B0)for p in basis]
    g=[val(L,r)for r in rs]
    g+=[I(mul(nodal([0,o,E]),L),z0),ar,det(Ex,residual)]+[dot(La,v)for v in C]
    if not extra:return g
    tap=residual[0]/Ex[0]
    htar=Target(h)
    lc=[-(htar[0]*Ey[1]-Ey[0]*htar[1])/det(Ex,Ey),
         -(Ex[0]*htar[1]-htar[0]*Ex[1])/det(Ex,Ey)]
    return g,dict(Q=P,Qv=Pv,Target=Target,beat=be,gama=ga,L=L,h=h,e=e,z=z,alpha=g4,beta=g5,
      theta=th,rs=rs,old=[0,tt,uu,xx,yy,h,e,z],a=a,hgate=htar,Ex=Ex,Ey=Ey,tap=tap,htaps=lc,
      dd=dd,W=W,v=v0,pivot=d3(M),La=La,C=C)
