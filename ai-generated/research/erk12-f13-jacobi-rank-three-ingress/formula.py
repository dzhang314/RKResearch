"""Four original physical primitive-axis equations; exact rational operations."""
def val(a,x):
    u=0
    for v in reversed(a):u=u*x+v
    return u

def I(a,x):return sum(b*x**(j+1)/(j+1)for j,b in enumerate(a))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c

def nodal(xs):
    a=[1]
    for x in xs:a=mul(a,[-x,1])
    return a

def det(u,v):return u[0]*v[1]-u[1]*v[0]
def scale(v,a):return [x*a for x in v]
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def J5(o):return [-o/132,5*o/33,-10*o/11,25*o/11,-5*o/2,o]
def quot(p,x):
    q=[p[-1]]*(len(p)-1)
    for j in range(len(q)-2,-1,-1):q[j]=p[j+1]+q[j+1]*x
    return q,p[0]+x*q[0]

def lin2(a,b,r):
    d=det(a,b)
    return [(r[0]*b[1]-a[1]*r[1])/d,(a[0]*r[1]-r[0]*b[0])/d]

def formula(s,z,x,e,pivot=0,extra=False,theta=None,h=None):
    o=s*0+1
    if theta is None:theta=5*o/2
    if h is None:h=o/2
    a=(12*theta**2-45*theta+40)/(15*(theta-2)**2)
    b=2/theta
    v=theta*a;w=v**3*(3*v*v-15*v+20)/16
    j=J5(o)
    K3=nodal([0,o,s])
    L=[val(K3,a)*a**i-w*val(K3,b)*b**i for i in range(3)]
    H=[mul(K3,[int(i==r)-int(pivot==r)*L[i]/L[pivot]for r in range(3)])
       for i in range(3)if i!=pivot]
    hh=h/z;ee=e/z
    K=nodal([0,o,s,x,hh])
    den=I(K,ee)
    y=I([0]+K,ee)/den
    F=lambda t:[I(f,t)for f in H]
    J=lambda t:-t*val(j,z*t)
    F1,Fs,Fx,Fy=map(F,[o,s,x,y])
    c=lin2(F1,Fs,[J(o),J(s)])
    ex,ey=([val(p,t)for p in H]for t in (x,y))
    p=dot(ex,c)
    tap=(dot(Fy,c)-J(y))/p
    Fy=[v-tap*f for v,f in zip(Fy,ex,strict=True)]
    K5=nodal([0,o,s,x,y])
    dh=I(K5,hh)
    u=I([0]+K5,hh)/dh
    P12=mul(K5,[-u,o])
    G=lambda t:I(P12,t)
    m=lin2(F1,Fs,[G(o),G(s)])
    gates=[dot(Fx,c)-J(x),dot(Fx,m)-G(x),dot(Fy,m)-G(y),val(j,e)]
    if not extra:return gates
    def der(f):return [(j+1)*x for j,x in enumerate(f[1:])]
    pol=[der([0]*i+nodal([0,0,o,o]))for i in range(3)]
    d0,d1,d2=[val(f,a)-w*val(f,b)for f in pol]
    sig_den=s*d0-d1
    sig_release=(s*d1-d2)/sig_den
    return gates,dict(y=y,K5=K5,H=H,L=L,ex=ex,ey=ey,h=h,tap=tap,den=den,dh=dh,
      r=u,P12=P12,old=[0,z,z*s,z*x,z*y,h,e],sig_den=sig_den,sig_release=sig_release,
      pair=det(F1,Fs),tapmode=p,c=c,m=m,theta=theta)
