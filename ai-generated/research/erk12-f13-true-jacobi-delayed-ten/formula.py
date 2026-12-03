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

def formula(s,z,x,e,pivot=2,tap_pivot=0,extra=False):
    o=s*0+1
    a=2*o/3;b=4*o/5;w=625*o/648;h=o/2
    j=J5(o)
    K3=nodal([0,o,s])
    L=[val(K3,a)*a**i-w*val(K3,b)*b**i for i in range(3)]
    H=[mul(K3,[int(i==r)-int(pivot==r)*L[i]/L[pivot]for r in range(3)])
       for i in range(3)if i!=pivot]
    hh=h/z;ee=e/z
    K=nodal([0,o,s,x,hh])
    den=I(K,ee)
    y=I([0]+K,ee)/den
    D=lambda t:t*val(j,z*t)
    def M(t):return [I(p,t)/D(t)for p in H]
    m1,ms,mx,my=map(M,[o,s,x,y])
    def aff(t):return [(a*(s-t)+b*(t-o))/(s-o)for a,b in zip(m1,ms,strict=True)]
    Fx,Fy=aff(x),aff(y)
    rx,ry=([u-v for u,v in zip(p,q,strict=True)]for p,q in ((mx,Fx),(my,Fy)))
    ex,ey=([val(P,t)for P in H]for t in (x,y))
    gates=rx+[det(ex,ry),val(j,e)]
    if not extra:return gates
    tap=ry[tap_pivot]*D(y)/ex[tap_pivot]
    K5=nodal([0,o,s,x,y])
    dh=I(K5,hh)
    r=I([0]+K5,hh)/dh
    P12=mul(K5,[-r,o])
    sig_den=(s-2)*o/27
    sig_release=(2*s/27-32*o/405)/sig_den
    return gates,dict(y=y,K5=K5,H=H,L=L,ex=ex,ey=ey,h=h,tap=tap,den=den,dh=dh,
      r=r,P12=P12,shift=det(m1,ms),D=[D(t)for t in (o,s,x,y)],
      old=[0,z,z*s,z*x,z*y,h,e],sig_den=sig_den,sig_release=sig_release)
