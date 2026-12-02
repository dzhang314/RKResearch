"""Actual moving fourth proper before fifth-delay repeat, and signed scalar circuit."""
from pathlib import Path
from hashlib import sha256
from types import SimpleNamespace
import sys

R=Path(__file__).resolve().parents[1]
p=R/"dirk14-twenty-polar-root-diagnostic"
pin=p/"SHA256SUMS"
assert sha256(pin.read_bytes()).hexdigest()=="9a8d66ab32221a602329a3ea89b0043aa042e38934a3f2ab59595473691d8789"
for ln in pin.read_text().splitlines():
    h,f=ln.split(maxsplit=1)
    assert sha256((p/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(p))
import chart
chart.DIM=4
from chart import D,P,B,Mx,ctx,dp,fit,guard,hull,nz,prod,rat
from sympy import Poly as SP, jacobi, symbols, Rational as Q
chart.X=X=P([0,1]);chart.O=P([1])
Z,I=D(0),D(1)
ctx.dps=115
def J(p):return p.J()
def IM(p):return J(p)(I)
def sq(a,b,c,i):
    return (-b+i*(b*b-4*a*c).sqroot())/(2*a)
def quad(f):
    o,p,m=f(Z),f(I),f(-I)
    return (p+m-2*o)/2,(p-m)/2,o
def lins(A,b):
    M=Mx([[x.v for x in row]for row in A])
    nz(M.det())
    r=list(M.solve(Mx([[v.v]for v in b])))
    ds=[list(M.solve(Mx([[v.ds[k]-sum(x.ds[k]*g for x,g in zip(row,r))]
                        for row,v in zip(A,b)]))) for k in range(chart.DIM)]
    return [D(v,[row[i]for row in ds])for i,v in enumerate(r)]
def powv(Y,k):return [x**k for x in Y]
def pure(Y,tar):return lins([powv(Y,k)for k in range(len(Y))],tar)
def close(v):
    assert 0 in v.v
    return v

r,u,z=rat(1,2),rat(1,5),rat(7,11)
hr,hu=rat(-1,144),rat(4,1125)
hz=-(r**3*u**3*(r+u)**2*(2*r-u)*(5*r*r-14*r*u+5*u*u))/(36*(r-1)*(r*r-4*r*u+u*u)**4)
la=3*(r-1)*(r-2)
g1=rat(1,6);g2=-g1
du=[r,u,z];ah=[hr,hu,hz]
Y0=[Z,I,*du];h0=[Z,Z,*ah];g0=[Z,g1,Z,Z,Z]
rows=[[Z],[rat(1,2),rat(1,2)]]
rows+=[pure(Y0[:3],[r,r*r/2,r**3/3]),pure(Y0[:4],[u,u*u/2,u**3/3,u**4/4+la*hu])]
P0=fit([r,u],[(dp(rows[k],powv(Y0,4))-Y0[k]**5/5)/h0[k]for k in (2,3)])
Q0=fit([r,u],[dp(rows[k],h0)/h0[k]for k in (2,3)])
rows+=[pure(Y0,[z,z*z/2,z**3/3,z**4/4+la*hz,z**5/5+P0(z)*hz])]
oldp=fit([Z,*du],[Z,*ah])
oldM=hull([Z,*du])

def ingress(v,es,ds):
    # The fourth separated proper height pays the original Ah relation.
    def q(e):
        p=oldp+e*oldM
        V=Q0+6*p(I)-la*p[3]-P0*p[4]
        return (J(p)(v)-p(v)*V(v))/oldM(v)
    eps=sq(*quad(q),es)
    p=oldp+eps*oldM
    hv=p(v)
    guard(hv)
    Y=Y0+[v];H=h0+[hv];G=g0+[Z]
    a6=lins([powv(Y,j)for j in range(5)]+[G],
            [v,v*v/2,v**3/3,v**4/4+la*hv,v**5/5+P0(v)*hv,hv])
    A=rows+[a6]
    C=fit(Y[2:6],[(dp(A[k],powv(Y,5))-Y[k]**6/6)/H[k]for k in range(2,6)])
    R=fit(Y[2:6],[dp(A[k],[x*y for x,y in zip(Y,H)])/H[k]for k in range(2,6)])
    T=lambda p:la*p[3]+P0*p[4]+C*p[5]
    guard(C[3])
    kap=6*p(I);M=oldM*(X-v)
    V=(Q0+kap-T(p)).cut(1);W=R+kap-T(X*p)
    f=X*V-W
    a0=(J(p)-p*V).quo(M,True)[0]
    B0=(J(X*p)-p*W).quo(M,True)-X*a0
    guard(a0)
    Tau=T(M)-6*M(I)
    C2=(J(M)+p*Tau).quo(M,True)
    assert all(0 in j.v for j in (a0*Tau-V*V+(1+V[1])*f).c)
    assert all(0 in j.v for j in (a0*(C2-V)+2*a0*V+(1+V[1])*B0).c)
    Q5=(a0*f+B0*V).cut(3)
    b,c=Q5[2]/Q5[3],Q5[1]/Q5[3]
    w=(-b-(b*b-4*c).sqroot())/2
    hw=p(w)-B0(w)*M(w)/f(w)
    for t in Y:guard(w-t)
    guard(V(w));guard(f(w));guard(M(w))
    guard(hw)
    def target(y,g,h):
        return [y,y*y/2,y**3/3+g,y**4/4+rat(3,2)*g+la*h,
                y**5/5+rat(9,5)*g+P0(y)*h,y**6/6+2*g+C(y)*h,
                g/2+h,Q0(y)*h,R(y)*h]
    Y+=[w];H+=[hw];G+=[Z]
    a7=lins([powv(Y,j)for j in range(6)]+[G], target(w,Z,hw)[:7])
    close(a7[-1])
    A+=[a7]
    p5=fit([Z,*Y[2:7]],[Z,*H[2:7]])
    Q6=(X-1)*p5;lc=Q6[6]
    Ql=Q6-lc*X**6
    Y+=[I];G+=[g2]
    Feat=[powv(Y,j)for j in range(7)]+[G]
    S=lambda p:6*((p(Z)+p(I))/2-J(p)(I))
    def last(h):
        tt=target(I,g2,h)
        x6=(h*(R(I)-Q0(I))-J(Ql)(I)-g2*S(Ql)-h*T(Ql)(I))/lc
        return lins(Feat,tt[:6]+[x6,tt[6]])
    a8,b8=last(Z),last(I)
    b8=[t-u for t,u in zip(b8,a8)]
    qa=b8[-1]
    qb=dp(b8[:-1],H)+a8[-1]-Q0(I)
    qc=dp(a8[:-1],H)
    hd=sq(qa,qb,qc,ds)
    guard(hd);guard(hd-2*p5(I))
    a8=[t+u*hd for t,u in zip(a8,b8)]
    H+=[hd];A+=[a8]
    assert all(0 in (dp(row,f)-u).v
               for row,y,g,h in zip(A,Y,G,H)
               for f,u in zip(Feat[:6]+[G,H,[t*v for t,v in zip(Y,H)]],target(y,g,h)))
    return SimpleNamespace(Y=Y,H=H,G=G,A=A,nodes=[I,*Y[2:7]],height=[hd/2,*H[2:7]],
                           w=w,h=hd,eps=eps,la=la,C=C,P=P0,Q=Q0,R=R,td=target)

t=symbols("t")
Gp=SP(jacobi(6,1,1,2*t-1),t).monic()
GG=P([D(B(str(Gp.nth(j))))for j in range(7)])
def scalar(a,s,v,eta,es,ds):
    H=ingress(v,es,ds)
    foot=a**4*(2*a*a-7*a+7)/(7*a*a-7*a+2)
    old=GG(a*s)-foot*GG(s)
    xb,ax=1-s,1-a*s
    W=X*hull([I,xb,ax])
    I0=[IM(W*X**i)for i in range(10)]
    gram=[[I0[i+j]for j in range(3)]for i in range(3)]
    base=lins(gram,[-z for z in I0[3:6]])
    hs=prod(H.height)
    wh=[u*prod(z for j,z in enumerate(H.height)if j!=i)/prod(u-v for j,v in enumerate(H.nodes)if j!=i)
         for i,u in enumerate(H.nodes)]
    mo=[eta**i*dp(wh,powv(H.nodes,i))for i in range(7)]
    V=lins(gram,mo[:3])
    c=[-I0[i+3]-dp(I0[i:i+3],base) for i in range(3,7)]
    A=[dp(I0[i:i+3],V)-mo[i]for i in range(3,7)]
    guard(c[0]);guard(foot);guard(GG(s));guard(GG(a*s))
    gam=c[0]/A[0]
    L=P([r+gam*v for r,v in zip(base,V)]+[I])
    beta=hs*gam
    U=eta**4*beta
    guard(U)
    F=[old,*[A[0]*c[j]-A[j]*c[0]for j in range(1,4)]]
    return SimpleNamespace(F=F,head=H,L=L,U=U,eta=eta,a=a,s=s,W=W,ax=ax,xb=xb)

def var(v0,k):return D(v0,[B(int(k==i))for i in range(chart.DIM)])
