"""Small field-generic polynomial and determinant routines, coefficients ascending."""
def val(p,x):
    v=x*0
    for z in reversed(p):v=x*v+z
    return v
def poly(roots,one):
    p=[one]
    for x in roots:p=mul(p,[-x,one])
    return p
def mul(a,b):
    c=[a[0]*0 for _ in range(len(a)+len(b)-1)]
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def add(a,b):
    z=a[0]*0
    return [(a[i] if i<len(a) else z)+(b[i] if i<len(b) else z) for i in range(max(len(a),len(b)))]
def sc(a,c):return [x*c for x in a]
def primitive(a):return [a[0]*0]+[x/(i+1)for i,x in enumerate(a)]
def I(p,x):return val(primitive(p),x)
def derivative(p):return [i*x for i,x in enumerate(p) if i]
def det2(a,b):return a[0]*b[1]-a[1]*b[0]
def det3(M):
    return sum(M[0][i]*(M[1][(i+1)%3]*M[2][(i+2)%3]-M[1][(i+2)%3]*M[2][(i+1)%3])for i in range(3))
def solve3(M,b):
    q=det3(M);id=range(3)
    return [det3([[b[i]if j==k else M[i][j] for j in id]for i in id])/q for k in id]
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))

def data(t,theta,rho,u,x,h):
    one=t*0+1;z=t*0
    y=1-h;s=u/rho
    X=x/rho;Y=y/rho
    p2=poly((h,y),one)
    R0=[-(132*h**3-246*h*h+114*h+1)/198,1-h,-2*(2*h*h-4*h+3)/3,z,one]
    R1=[-2*h*(h-1)**2/5,-3*(h-1)*(h+1)/5,4*(h-2)/5,one]
    R4=add(R0,sc(R1,t))
    J5=[one*a/b for a,b in ((-1,132),(5,33),(-10,11),(25,11),(-5,2),(1,1))]
    Ls=[[z]*(1+i)+p2 for i in range(3)]
    G=poly((z,one,s),one)
    M=[[I([z]*i+G,a)for i in range(3)]for a in (one,s,X)]
    ps=[mul(G,solve3(M,[val(L,a)/rho for a in (rho,u,x)]))for L in Ls]
    Pstar=mul(G,solve3(M,[-a*val(J5,a)/rho for a in (rho,u,x)]))
    a=(12*theta**2-45*theta+40)/(15*(theta-2)**2);b=2/theta;q=theta*a
    omega=q**3*(3*q*q-15*q+20)/16
    lam=lambda P:val(P,a)-omega*val(P,b)
    blind=[lam(P)for P in ps]
    hy=[rho*I(P,Y)-val(L,y)for L,P in zip(Ls,ps,strict=True)]
    fx=[val(P,X)for P in ps]
    fy=[val(P,Y)for P in ps]
    gates=[val(R4,c)for c in (rho,u,x)]+[det3((blind,hy,fx)),lam(Pstar)]
    return gates,dict(R4=R4,Ls=Ls,ps=ps,blind=blind,hy=hy,fx=fx,fy=fy,H=M,alpha=a,beta=b,q=q,
                      Pstar=Pstar,J5=J5,p2=p2,omega=omega,scales=(rho,u,x,y,h),s=s,X=X,Y=Y)
