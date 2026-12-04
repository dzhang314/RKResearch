
import sympy as S
from functools import lru_cache
from math import prod
F=S.Rational
N=11
PAT=[(i,j) for i in range(N) for j in range(i)]
def vdot(x,y):return sum(a*b for a,b in zip(x,y))
def kp(t):return t*(t-1)
def qp(t):return kp(t)**2
def qd(t):return 2*kp(t)*(2*t-1)
def poly(nodes):
    p=[1]
    for c in nodes:
        v=[0]*(len(p)+1)
        for j,z in enumerate(p):v[j]-=c*z;v[j+1]+=z
        p=v
    return p
def moment(pol,j=0,one=1):
    return sum(one*c/(i+j+1) for i,c in enumerate(pol))
def setup(a,cl,beta=0,frac=None):
    one=a*0+1;zero=a*0
    if frac is None:frac=one/8
    b=a+qp(a)/qd(a)
    T=[a,b]+list(cl)+[zero]
    assert len(T)==N
    nod=[T[-1],one]+T[1:-1]
    weights=[moment(poly(nod[:k]+nod[k+1:]),one=one)/prod(t-u for j,u in enumerate(nod)if j!=k)for k,t in enumerate(nod)]
    mass=[zero]+weights[2:]+[frac]
    head=[weights[1],weights[0]-frac]
    c=T[-2]
    beta0=2*a*c/3
    alpha=-a*c*c/2-beta*c
    L=[mass[i]*T[i]for i in range(N)]
    H=[[qd(t)for t in T],[t*qd(t)+qp(t)for t in T]]
    for d in range(2,6):H.append([kp(t)*prod(t-u for u in T[:d]) for t in T])
    E=[one]+[zero]*(N-1)
    return locals()
def linear(a,cl,beta=0,frac=None,shape3=False,xi=None,prepaid=0):
    dat=setup(a,cl,beta,frac)
    T,mass,H,E,L,alpha,beta0,zero,one=(dat[k]for k in ["T","mass","H","E","L","alpha","beta0","zero","one"])
    M=[];rhs=[];tags=[]
    def row(p,y,tag):
        M.append([p(i,j)for i,j in PAT]);rhs.append(y);tags.append(tag)
    for k in range(N-1):
        row(lambda i,j:(T[i]-a)if j==k else zero,
            mass[k]*(T[k]**2/2-a*T[k]),("M1",k))
        if k!=N-2:
            row(lambda i,j:(T[i]**2-beta0)if j==k else zero,
                mass[k]*(T[k]**3/3-beta0*T[k]),("Q2",k))
    for k in range(1,N-2):
        for d in range(1 if k==1 else 2):
            row(lambda i,j:H[d][j]if i==k else zero,
                -mass[k]*qp(T[k])*T[k]**d,("H5",k,d))
    for d,e in enumerate([E]+H[2:]):
        row(lambda i,j:e[j],vdot(L,e),("nu",d))
    if shape3:
        for k in range(N-2):
            row(lambda i,j:(T[i]**3+alpha+beta*T[j])if j==k else zero,
                mass[k]*T[k]**4/4+(alpha+beta*T[k])*L[k],("Q3",k))
    for d,e in enumerate([E]+H[2:4]):
        row(lambda i,j:T[i]**4*e[j],sum(x*t**5*h/5 for x,t,h in zip(mass,T,e)),("Q4",d))
    for d,e in enumerate([E]+H[2:5]):
        row(lambda i,j:T[i]**3*e[j],sum(x*t**4*h/4 for x,t,h in zip(mass,T,e)),("D3",d))
    if xi is not None:
        nu=charted_nu(dat,xi);dat["nu"]=nu
        row(lambda i,j:one if j==1 else zero,L[1]-nu[1],("nu_pivot",1))
        if prepaid:
            for d,e in enumerate([E]+H[2:5]):
                if prepaid==1 and d==3:continue
                row(lambda i,j:nu[i]/mass[i]*e[j],zero,("N",d))
            if prepaid>1:
                for d,e in enumerate([E]+H[2:4]):
                    row(lambda i,j:nu[i]*T[i]/mass[i]*e[j],zero,("nuTB",d))
    return M,rhs,tags,dat
def dense(w,zero=0):
    B=[[zero]*N for _ in range(N)]
    for (i,j),x in zip(PAT,w):B[i][j]=x
    return B

def next_column(dat,j):
    T,mass,a,v,bb=(dat[k]for k in ("T","mass","a","c","beta0"))
    r=mass[j]*(T[j]**2/2-a*T[j])
    s=mass[j]*(T[j]**3/3-bb*T[j])
    vv=3*(s-bb*r/a)/v**2
    ww=((v-a)*vv-r)/a
    return vv,ww
def charted_nu(dat,xi):
    T,mass,a,v,one,zero=(dat[k]for k in ("T","mass","a","c","one","zero"))
    U=T[1:-1];sig=[one/(kp(t)*prod(t-s for s in U if t!=s))for t in U]
    j=N-3
    m1=mass[j]*T[j]-sum(next_column(dat,j))
    m2=mass[j+1]*v*v/(2*a)
    at0=m1/sig[-2];at1=m2/sig[-1]
    x,y=U[-2:]
    P=lambda t:(at0*(y-t)+at1*(t-x))/(y-x)+xi*(t-x)*(t-y)
    return [zero]+[s*P(t)for s,t in zip(sig,U)]+[zero]
def modpiv(M,p=1000003):
    def mod(x):
        z=F(x);return int(z.p)*pow(int(z.q),-1,p)%p
    m=[list(map(mod,row))for row in M];I=list(range(len(m)));R=[];C=[]
    for k in range(len(m[0])):
        i=next((i for i in range(len(R),len(m))if m[i][k]),None)
        if i is None:continue
        r=len(R);m[i],m[r]=m[r],m[i];I[i],I[r]=I[r],I[i]
        c=pow(m[r][k],-1,p);m[r]=[z*c%p for z in m[r]]
        for i in range(r+1,len(m)):
            c=m[i][k]
            if c:m[i]=[(x-c*z)%p for x,z in zip(m[i],m[r])]
        R.append(I[r]);C.append(k)
    return R,C
def exact_linear(M,rhs,frees=None):
    from sympy.polys.matrices import DomainMatrix
    R,C=modpiv(M)
    cc=[j for j in range(len(M[0])) if j not in C]
    x=[F(0)]*len(M[0])
    for j,z in zip(cc,([F(0)]*len(cc) if frees is None else frees)):x[j]=z
    Sq=S.Matrix([[M[i][j]for j in C]for i in R])
    rr=S.Matrix([rhs[i]-sum(M[i][j]*x[j]for j in cc)for i in R])
    A=DomainMatrix.from_Matrix(Sq);B=DomainMatrix.from_Matrix(rr)
    num,den=A.solve_den(B);dv=A.domain.to_sympy(den)
    for j,z in zip(C,num.to_Matrix()):x[j]=z/dv
    res=[vdot(r,x)-y for r,y in zip(M,rhs)]
    return x,res,R,C
a=F(1,4);cl=list(map(F,["1/11","2/13","4/13","6/11","7/11","8/11","9/11","10/11"]))

def tail_w(dat,nu,j):
    T,ma,a,c,bb=(dat[k]for k in ("T","mass","a","c","beta0"))
    if j==N-2:
        return [ma[j]*(T[j]*a-T[j]**2/2)/a]
    if j==N-3:return list(next_column(dat,j))
    assert j==N-4
    z0=ma[j]*T[j]-nu[j]
    z1=ma[j]*T[j]**2/2-a*nu[j]
    z2=ma[j]*T[j]**3/3-bb*nu[j]
    o,v=T[-3:-1]
    x=(z2-v*z1)/(o*(o-v));y=(z2-o*z1)/(v*(v-o))
    return [x,y,z0-x-y]
def sdirk(D,P):
    return 0
def codim1(dat,nu):
    T,ma,a,v,one=(dat[k]for k in ("T","mass","a","c","one"))
    border=[]
    for j in [N-3,N-4]:
        w=tail_w(dat,nu,j)
        n=sum(nu[i]*z/ma[i]for i,z in enumerate(w,j+1))
        d=sum(T[i]**3*z for i,z in enumerate(w,j+1))-ma[j]*T[j]**4/4
        border.append(((T[j]-v)*nu[j],n,d))
    k=-a*v*v/2
    (x,n,d),(y,m,e)=border
    x0=d-k*nu[N-3];y0=e-k*nu[N-4]
    det=x*m-n*y
    beta=(x0*m-n*y0)/det;gamma=(x*y0-x0*y)/det
    j=N-5
    row=[(T[i]**3-gamma*nu[i]/ma[i])*int(p==j)for i,p in PAT]
    rhs=ma[j]*T[j]**4/4+(k+beta*(T[j]-v))*nu[j]
    return row,rhs,beta,gamma,det
def overlay(a,cl,xi,frac=None):
    M,rhs,tags,d=linear(a,cl,xi=xi,prepaid=2,frac=frac)
    row,y,beta,gamma,det=codim1(d,d["nu"])
    M.append(row);rhs.append(y);tags.append(("cubic",))
    d.update(beta=beta,gamma=gamma,det=det)
    return M,rhs,tags,d

from sympy.polys.matrices import DomainMatrix
def invert_affine(a,cl):
  M,b0,tags,d=linear(a,cl,xi=F(0))
  _,bt,_,_=linear(a,cl,xi=F(1))
  b1=[z-y for z,y in zip(bt,b0)]
  R,C=modpiv(M);Cm=[i for i in range(len(PAT))if i not in C]
  m=S.Matrix([[M[i][j]for j in C]for i in R])
  q=S.Matrix([[b0[i],b1[i]]+[-M[i][j]for j in Cm]for i in R])
  A=DomainMatrix.from_Matrix(m);B=DomainMatrix.from_Matrix(q);num,den=A.solve_den(B)
  out=S.zeros(len(PAT),q.cols)
  for j,v in zip(C,(num.to_Matrix()/A.domain.to_sympy(den)).tolist()):out[j,:]=S.Matrix([v])
  for i,j in enumerate(Cm):out[j,i+2]=1
  assert S.Matrix(M)*out==S.Matrix([[b0[i],b1[i]]+[0]*len(Cm)for i in range(len(M))])
  return out

a=F(27,100);cl=list(map(F,["7/25","1/2","9/20","37/100","51/100","1/5","3/20","1/4"]))
x=S.symbols("x")
B=invert_affine(a,cl);M,rhs,tags,d=linear(a,cl,xi=x,prepaid=2)
g=(S.Matrix(M[-7:])*B).applyfunc(S.expand)
Aq=g[:,2:];rr=(-g[:,0]-x*g[:,1]).applyfunc(S.expand)
R,C=modpiv(Aq.subs(x,F(1,34743)).tolist())
k=next(j for j in range(7)if j not in R)
PIV=Aq[R,C].det(method="domain-ge")
gate=S.factor(S.cancel(Aq[R+[k],C].row_join(rr[R+[k],:]).det(method="domain-ge")/PIV))
P=S.Poly(S.fraction(gate)[0],x);aa,bb,cc=P.all_coeffs();dis=bb*bb-4*aa*cc
assert P.degree()==2 and dis>0 and not S.integer_nthroot(int(dis),2)[1]
assert P.eval(F(18,10**5))*P.eval(F(19,10**5))<0
mod=lambda f:S.Poly(f,x,domain=S.QQ).rem(P).as_expr()
assert mod(PIV)!=0
assert mod(S.fraction(gate)[1])!=0
T0=setup(a,cl)
assert all(T0["mass"][1:])and all(T0["head"])
assert all(Aq[R,C].cols==6 for i in (0,))
print("pivots",R,C,"roots",P.intervals(eps=F(1,10**15)),"exact feasible")
# Algebraic reconstruction from the six fixed elementary pivots; all
# expressions are reduced modulo the irreducible scalar gate.
from sympy.polys.matrices import DomainMatrix
K=S.QQ.algebraic_field(S.sqrt(dis));xr=K.from_sympy((-bb-S.sqrt(dis))/(2*aa))
assert K.to_sympy(xr).evalf()>F(18,10**5)
def cv(e):
    f=S.Poly(e,x);tot=K.zero
    for v in f.all_coeffs():tot=xr*tot+K.convert(v)
    return tot
m=DomainMatrix([[cv(Aq[i,j])for j in C]for i in R],(6,6),K)
r=DomainMatrix([[cv(rr[i,0])]for i in R],(6,1),K)
num,den=m.solve_den(r)
y=[K.zero]*Aq.cols
for j,entry in zip(C,num.to_list()):y[j]=K.quo(entry[0],den)
assert all(sum((cv(Aq[i,j])*y[j]for j in range(len(y))),K.zero)==cv(rr[i,0])for i in range(7))
coef=[K.one,xr]+y
ww=[sum((K.convert(B[i,j])*coef[j]for j in range(len(coef))),K.zero)for i in range(B.rows)]
assert all(sum((cv(v)*w for v,w in zip(row,ww)),K.zero)==cv(r0)for row,r0 in zip(M,rhs))

# With the previous one remaining affine freedom, pay the cubic cofactor
# relation exactly without asking one more scalar equation of the mesh.
T=[K.convert(t) for t in d["T"]]
ma=[K.convert(t)for t in d["mass"]]
nu=[cv(t)for t in d["nu"]]
# Arithmetic tail fit; use the fixed elementary W columns determined by
# their two/three available physical receivers.
def get(w,i,j):return K.zero if j>=i else w[PAT.index((i,j))]
def fill(ss):
    cc=[K.one,xr]+ss
    return [sum((K.convert(B[i,j])*cc[j]for j in range(len(cc))),K.zero)for i in range(B.rows)]
H=[list(map(K.convert,vec))for vec in d["H"]]
E=list(map(K.convert,d["E"]))
def az(W,j,i):return get(W,i,j)
v=T[-2];a0=T[0]
k0=-a0*v*v/2
def n_at(W,j):return sum((nu[i]*get(W,i,j)/ma[i]for i in range(j+1,N)),K.zero)
def d_at(W,j):return sum((T[i]**3*get(W,i,j)for i in range(j+1,N)),K.zero)-ma[j]*T[j]**4/4
ta,tb=N-3,N-4
A1=(T[ta]-v)*nu[ta];A2=(T[tb]-v)*nu[tb]
B1=n_at(ww,ta);B2=n_at(ww,tb)
D1=d_at(ww,ta)-k0*nu[ta];D2=d_at(ww,tb)-k0*nu[tb]
dt=A1*B2-B1*A2
assert dt
beta=(D1*B2-B1*D2)/dt
gamma=(A1*D2-D1*A2)/dt
def gate6(W):
    j=N-5
    return d_at(W,j)-(k0+beta*(T[j]-v))*nu[j]-gamma*n_at(W,j)
free=[j for j in range(len(y))if j not in C]
for f in free:
    col=DomainMatrix([[cv(Aq[i,f])]for i in R],(6,1),K)
    nn,dd=m.solve_den(col)
    dy=[K.zero]*len(y);dy[f]=K.one
    for j,z in zip(C,nn.to_list()):dy[j]=-K.quo(z[0],dd)
    w1=fill([z+t for z,t in zip(y,dy)])
    slope=gate6(w1)-gate6(ww)
    if slope:
        y=[z-t*gate6(ww)/slope for z,t in zip(y,dy)]
        ww=fill(y)
        break
else:raise AssertionError("lost cofactor affine direction")
assert all(sum((cv(v)*w for v,w in zip(row,ww)),K.zero)==cv(r0)for row,r0 in zip(M,rhs))
assert all(d_at(ww,j)==(k0+beta*(T[j]-v))*nu[j]+gamma*n_at(ww,j)for j in range(N))
Braw=[[get(ww,i,j)/ma[i]if i else K.zero for j in range(N)]for i in range(N)]
Nrow=[n_at(ww,j)for j in range(N)]
NB=[sum((Nrow[i]*Braw[i][j]for i in range(N)),K.zero)for j in range(N)]
assert not all(sum((z*h for z,h in zip(NB,vv)),K.zero)==K.zero for vv in [E]+H[2:4])

print("Exact cubic cofactor relation; only NB on the three original testers remains.")
# Uniqueness of N from literal tail:
J=N-5
left_rows=[[K.one]*4,[T[i]for i in range(J+1,N)],[T[i]**2 for i in range(J+1,N)],
            [T[i]**3-gamma*nu[i]/ma[i]for i in range(J+1,N)]]
cert=DomainMatrix(left_rows,(4,4),K)
assert cert.det()
def interp(u,y,x):
    return sum((yy*prod((x-v)/(t-v) for v in u if v!=t)for t,yy in zip(u,y)), K.zero)
U=T[1:-1];sig=[K.one/(kp(t)*prod(t-s for s in U if t!=s))for t in U]
J=6
pred=[K.zero]+[s*interp(T[J:-1],[Nrow[i]/sig[i-1] for i in range(J,N-1)],t)
               for s,t in zip(sig,U)]+[K.zero]
assert pred==Nrow
print("The four literal tail columns pin the whole cubic N cofactor, so NB is linear in the last affine entry.")
