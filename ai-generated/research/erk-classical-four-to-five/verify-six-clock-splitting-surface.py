from math import prod
import sympy as s
from functools import cache
Q=s.Rational
@cache
def extend(t):
    out={tuple(sorted(t+((),)))}
    for i,x in enumerate(t):
        for e in extend(x): out.add(tuple(sorted(t[:i]+(e,)+t[i+1:])))
    return out
F=[{()}]
for j in range(1,5): F.append(set().union(*(extend(t) for t in F[-1])))
assert list(map(len,F))==[1,1,2,4,9]
n=lambda t:1+sum(map(n,t))
D=lambda t:n(t)*prod(map(D,t))
def weight(A):
    @cache
    def W(t):
        return tuple(prod(v) for v in zip(*(A*s.Matrix(W(x)) for x in t))) if t else (1,)*A.rows
    return W

def head(rows, output):
    A=s.Matrix([[Q(v) for v in line.split()]+[0]*(6-i) for i,line in enumerate(rows)])
    b=s.Matrix([[Q(v) for v in output.split()]])
    W=weight(A)
    assert all((b*s.Matrix(W(t)))[0]*D(t)==1 for t in set().union(*F))
    c=A*s.ones(6,1)
    C=s.diag(*c)
    g=A*c-C*c/2
    h=A*C*c-C**2*c/3
    k=A*g
    assert s.Matrix.hstack(g,C*g,h,k).rank()==3
    assert s.Matrix.hstack(*(s.Matrix(W(t)) for t in set().union(*F[:4]))).rank()==6
    return A,b,c,C,g

def verify_extension(A,b,c,C,g,L,new,beta):
    X=s.Symbol("X")
    W=weight(A)
    old=list(c); nodes=old+new
    gnew=[L.subs(X,x) for x in new]
    assert all(beta[i]*(g[i]-L.subs(X,old[i]))==-b[i]*L.subs(X,old[i]) for i in range(6))
    oldh=A*C*c-C**2*c/3
    oldk=A*g
    M=s.Matrix([[beta[i+6]*x**j for i,x in enumerate(new)] for j in range(3)])
    moment=lambda v:list(M.inv()*s.Matrix([-sum(beta[i]*old[i]**j*v[i] for i in range(6)) for j in range(3)]))
    hn,kn=moment(oldh),moment(oldk)
    x,y,z=new
    d=beta[6]*(y-x)*(z-x)/(2*beta[7]*(z-y))
    e=(beta[6]*(z-x)-beta[7]*d)/beta[8]
    f=beta[7]*(z-y)/beta[8]
    def solve(matrix, values):
        solution = matrix.gauss_jordan_solve(s.Matrix(values))[0]
        return list(solution.subs(dict.fromkeys(solution.free_symbols, 0)))
    t3=[(),((),),((),()),(((),),)]
    a1=solve(s.Matrix([W(t) for t in t3]),[x,x*x/2+gnew[0],x**3/3+hn[0],x**3/6+hn[0]/2+kn[0]])
    @cache
    def W1(t):
        return W(t)+(prod(sum(a1[i]*W(j)[i] for i in range(6)) for j in t),)
    T4=set().union(*F[:4])
    B=beta[7]*(z-y)*d
    l=solve(s.Matrix([W(t) for t in T4]),[(z/(n(t)+1)-Q(1,n(t)+2))/D(t)-B*W1(t)[-1] for t in T4])
    A2=[(l[j]-sum(beta[i]*(z-old[i])*A[i,j] for i in range(6))-beta[6]*(z-x)*a1[j])/(beta[7]*(z-y)) for j in range(6)]
    AA=[list(A.row(i))+[0,0,0] for i in range(6)]+[a1+[0,0,0],A2+[d,0,0]]
    AA.append([(beta[j]*(z-nodes[j])+(1-z)*(b[j] if j<6 else 0)-sum(beta[i]*AA[i][j] for i in range(8)))/beta[8] for j in range(9)])
    assert [sum(r) for r in AA]==nodes and AA[-1][-3:]==[e,f,0]
    W9=weight(s.Matrix(AA))
    trees=set().union(*F,*(extend(t) for t in F[-1]))
    assert len(trees)==37 and all(sum(bi*wi for bi,wi in zip(beta,W9(t)))*D(t)==1 for t in trees)
    assert sum(bi*wi for bi,wi in zip(beta,W9(((),)*6)))*7!=1

def precision_five():
    rows=['','1/3','-103/160 183/160','50629/33990 14261/11330 -2392/1545','801/515 347913/66950 -13648/2575 -693/13390','10303/12978 180575/1237236 0 10825/112476 -25/693']
    A,b,c,C,g=head(rows,"55/504 81/208 40/189 -1375/6552 125/3024 11/24")
    assert (b*C**5*s.ones(6,1))[0]==Q(1,6)
    X=s.Symbol('X'); P=s.prod(X-v for v in c[1:]); G=s.interpolate(list(zip(c[1:],g[1:])),X)
    R1=(b*C**3*g)[0]
    theta=c[1]-b[1]*g[1]*s.diff(P,X).subs(X,c[1])/R1
    assert all(b[i]*g[i]*s.diff(P,X).subs(X,c[i])==R1*(c[i]-theta) for i in range(1,6))
    alpha,beta,chi=[G.coeff(X,j) for j in (4,3,2)]
    S=-s.expand(P).coeff(X,4); E=s.expand(P).coeff(X,3)
    assert beta+alpha*S==alpha*theta
    C0=chi-alpha*E; h=s.expand((3*X+theta)*(X-theta)+(beta*X-C0)/alpha); p=s.expand((X-theta)*P)
    assert theta==Q(-7,27) and alpha==Q(-405,352) and C0==Q(-2357,704)
    assert h==s.expand((21870*X**2-30429*X-21703)/7290)
    assert s.Poly(h**3-27*p,X).degree()==4
    assert s.gcd(h,p)==1
    print('17 rooted conditions and precision five, ranks 3/6, exact Tate coefficients and discriminant order 2 at infinity')

    # The same head passes the reduced denominator pole test at each old nonzero clock.
    for clock in c[1:]:
        uu=(X-theta)*(X-clock); ff=s.cancel(P/(X-clock))
        ds=s.Poly((h-uu)**2-4*ff,X); es=s.Poly(uu*(h-2*uu)-ff,X)
        assert es.degree()==2 and s.gcd(ds,es).degree()==0
        assert s.gcd(es,s.Poly(X*p,X)).degree()==0

    # Construct the three-fresh continuation on the same exact head.
    s0=Q(1,3); z0=Q(1,2)
    us=(X-theta)*(X-s0); fs=s.cancel(P/(X-s0))
    disc=s.expand((h-us)**2-4*fs)
    assert s.Poly(disc,X).degree()==2 and s.gcd(disc,s.diff(disc,X))==1 and s.gcd(disc,X*p*(h-3*us))==1
    w0=(h-us).subs(X,z0)
    zeta=list(set(s.solve(disc-w0*w0,X))-{z0})[0]
    assert zeta==Q(4293397,2780798)
    hh,pp,uu,ff=[f.subs(X,zeta) for f in (h,p,us,fs)]
    v=(hh-uu+w0)/2; xx=-ff; yy=ff*v
    m=(3*xx**2-hh*yy)/(2*yy+hh*xx+pp)
    nline=yy-m*xx
    xx2=m*m+hh*m-2*xx; yy2=-(m+hh)*xx2-nline-pp
    u2=-pp/xx2; v2=yy2*u2/pp; w2=hh-u2-v2
    assert u2*v2*w2==pp
    assert u2 == uu*disc.subs(X,zeta)/(uu*(hh-2*uu)-ff)
    new=[zeta-v/(zeta-theta) for v in (u2,v2,w2)]
    old=list(c); assert len(set(new+old))==9
    # Recover L directly from the congruence; the leading and next-to-leading terms cancel.
    freshQ=s.prod(X-v for v in new)
    phi=R1/(alpha*(zeta-theta))*(X-zeta)
    L=s.cancel((R1*(X-theta)*freshQ+phi*G-phi.coeff(X,1)*alpha*P)/phi)
    assert s.Poly(L,X).degree()<=1 and L.subs(X,0)!=0
    nodes=old+new
    der=lambda i:s.prod(nodes[i]-nodes[j] for j in range(9) if i!=j)
    beta=[b[i] if i<6 else 0 for i in range(9)]
    beta=[beta[i]+x*phi.subs(X,x)/der(i) for i,x in enumerate(nodes)]
    assert all(beta[6:]) and all(sum(beta[i]*nodes[i]**j for i in range(9))==Q(1,j+1) for j in range(6))
    verify_extension(A,b,c,C,g,L,new,beta)

def inexact():
    rows=['','1/4','2/15 1/5','-1/5 7/10 0','9261/64000 1449/4000 -36639/64000 28497/32000','0 -357/23 8856/295 -84/5 4480/1357']
    A,b,c,C,g=head(rows,"1/9 -16/207 135/236 0 32000/85491 5/252")
    old=list(c)
    assert c[0]==0 and len(set(c))==6 and all(g[1:])
    R0=(b*C**5*s.ones(6,1))[0]-Q(1,6)
    R1=(b*C**3*g)[0]
    assert R0==Q(-43,28800) and R1
    X=s.Symbol('X')
    P=s.prod(X-u for u in c[1:]); N=X*P
    G=s.interpolate(list(zip(c[1:],g[1:])),X)
    alpha,bet,chi=[G.coeff(X,j) for j in (4,3,2)]
    theta=c[1]-b[1]*g[1]*s.diff(P,X).subs(X,c[1])/R1
    assert all(b[i]*g[i]*s.diff(P,X).subs(X,c[i])==R1*(c[i]-theta) for i in range(1,6))
    assert theta==Q(1,2) and alpha
    S=-s.expand(P).coeff(X,4); E=s.expand(P).coeff(X,3)
    assert bet+alpha*S==alpha*theta
    r=R1/R0; m=r*(X-theta)
    rho=(r-chi+alpha*E+theta*bet)/alpha
    assert rho
    a=c[1]; bb=theta+rho/(a-theta)
    H=(X-a)*(X-bb); DD=alpha*(X+theta-a-bb)
    J=s.gcd(P,H); U=s.cancel(H/J); PP=s.cancel(P/J)
    k=s.degree(J)
    print('inexact old R0',R0, 'theta',theta,'rho',rho, 'chosen',a,bb, 'recycled',k)
    if k==2:
        assert bb in c and a!=bb
        choices=([Q(i,7)] for i in range(1,10))
        recycled=[a,bb]
    else:
        q_b=-DD.subs(X,bb)*PP.subs(X,bb)/m.subs(X,bb)
        assert q_b
        choices=([bb+Q(i,7),bb+7*q_b/i] for i in range(1,10))
        recycled=[a]
    for fresh in choices:
        if len(set(fresh+old))!=6+len(fresh) or any(U.subs(X,t)==0 for t in fresh):continue
        qq=s.prod(X-t for t in fresh)
        L=s.cancel((U*G-DD*PP-m*qq)/U)
        assert s.Poly(L,X).degree()<=1
        if any(g[old.index(t)]==L.subs(X,t) for t in recycled):continue
        break
    else: raise RuntimeError('guard failure')
    new=recycled+fresh
    nodes=old+new
    domain=old+fresh
    der=lambda x:s.prod(x-t for t in domain if t!=x)
    PH=-R0*X*U
    beta=[b[i]+PH.subs(X,t)/der(t) for i,t in enumerate(old)]
    newweights=[]
    for t in recycled:
        i=old.index(t)
        left=-b[i]*L.subs(X,t)/(g[i]-L.subs(X,t))
        newweights.append(beta[i]-left)
        beta[i]=left
    beta+=newweights+[PH.subs(X,t)/der(t) for t in fresh]
    assert len(beta)==9 and all(beta[6:])
    assert all(sum(beta[i]*nodes[i]**j for i in range(9))==Q(1,j+1) for j in range(6))
    assert all(beta[i]*(g[i]-L.subs(X,old[i]))==-b[i]*L.subs(X,old[i]) for i in range(6))
    verify_extension(A,b,c,C,g,L,new,beta)


if __name__=="__main__":
    precision_five()
    inexact()
    print("Both controls: 17 head and 37 extended rooted conditions; seventh-order bush fails.")
