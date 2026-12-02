"""Distinct raw D3 rank two, D4 release, and first genuine quadratic fifth."""
import sympy as S
from itertools import product
Y=S.Symbol("Y"); Q=S.Rational
zero,one=S.Integer(0),S.Integer(1)

def wordvec(G,ys,maxlen):
    N=len(ys); vv={"":(S.ones(N,1),one)}
    for k in range(1,maxlen+1):
        for bits in product("LY",repeat=k):
            W="".join(bits)
            v,n=vv[W[1:]]
            if W[0]=="Y":vv[W]=S.diag(*ys)*v,n
            else:vv[W]=S.Matrix([sum(a*x for a,x in zip(row,v))for row in G]),n/k
    return vv

def open6(s,b):
    a=s;dp=s-Q(3,2);ds=-s*s/2-3*(1-s)*b/s
    k=-s**3*(1-s)/(2*(2*s-1))
    assert b and dp and ds
    ys=[zero,a,one,s,one,s]
    dv=[zero,-a*a/2,dp,ds,-dp,-ds]
    A=(dp+one/2)/a
    B=(s*s/2+ds-b)/a
    G=[[],[a],[1-A,A],[s-B-b,B,b]]
    L=S.Matrix([[o**i for o in ys[:5]]for i in range(3)]+[dv[:5]])
    inv=L[:,:4].inv()
    def ef(row,j):
        y=ys[j]
        return sum(v*x*x for v,x in zip(row,ys))-y**3/3,sum(v*d for v,d in zip(row,dv))
    v=ef(G[2],2)
    G.append(list(inv*S.Matrix([one,one/2-dp,one/3-v[0],-v[1]])))
    v=ef(G[3],3)
    G.append(list(inv*(S.Matrix([s,s*s/2-ds,s**3/3-v[0],-v[1]])-k*L[:,4]))+[k])
    W=wordvec(G,ys,4)
    d=W["LY"][0]-S.Matrix([y*y/2 for y in ys])
    e=W["LYY"][0]-S.Matrix([y**3/3 for y in ys])
    f=W["LLY"][0]-W["LYY"][0]/2
    g=W["LYYY"][0]-S.Matrix([y**4/4 for y in ys])
    h=W["LYLY"][0]-W["LYYY"][0]/2
    assert d==S.Matrix(dv)
    c=S.Matrix.hstack(d,S.diag(*ys)*d)
    assert c.rank()==S.Matrix.hstack(c,e,f).rank()==2
    pool=lambda v:[(v[2]+v[4])/2,(v[3]+v[5])/2]
    assert all(pool(v)==[0,0]for v in (d,e,f))
    eta=pool(h)[0]/pool(g)[0]
    assert pool(h-eta*g)==[0,0]
    d4=S.Matrix.hstack(c,h-eta*g)
    assert d4.rank()==3
    print('true rank2 cubic raw contrast, rank1 quartic scalar, rank3 raw fourth contrast')
    return G,ys,W

def scale(s,u,alpha):
    P=Y*(Y-1)*(Y-s)
    I=S.integrate(P,Y)
    K=S.cancel(I/Y**2)
    Ip=S.integrate(I,Y)
    N=((Y-s)*I.subs(Y,1)+(1-Y)*alpha*I.subs(Y,s))/(1-s)
    def ratio(y):
        y=S.sympify(y)
        return S.cancel(N.subs(Y,y)/I.subs(Y,y))
    r=ratio(s)
    assert r==alpha and ratio(1)==1
    v=S.cancel(N*Ip/Y**2)
    E=(Y-1)*(Y-s)*(Y-u)
    C=S.interpolate([(y,ratio(y)*Ip.subs(Y,y))for y in [one,s,u]],Y)
    f,rem=S.div(S.expand(v-K*C),E,Y)
    assert rem==0 and S.degree(f,Y)<=1
    t=S.solve(f,Y)[0]
    assert all(y not in (0,s,1,u) for y in (t,))
    assert ratio(u) and ratio(t)
    return t,ratio(u),ratio(t),f

def grow(G,ys,gamma,y,rat,deg,nfree=zero):
    assert deg in (4,5)
    WW=wordvec(G,ys,deg)
    comp=[(one,one),(ys[3],gamma[1])]
    if deg>4:comp.append((ys[6],gamma[2]))
    def prev(v):
        z=[(v[2]+v[4])/2,(v[3]+v[5])/2]
        if deg>4:z.append(v[6])
        return z
    inputs=[W for W in WW if len(W)<deg]
    M=S.Matrix.hstack(*(WW[W][0]for W in inputs)).T
    rhs=[]
    for W in inputs:
        V,n=WW["L"+W]
        d=len(W)+1
        if d<=3:rhs.append(n*y**d)
        else:
            profile=[rr*(xx-n*x**d)for xx,(x,rr) in zip(prev(V),comp)]
            ww=deg-2 if d==deg else 2
            pol=S.interpolate([(x,val)for (x,rr),val in zip(comp[:ww],profile[:ww])],Y)
            rhs.append(n*y**d+pol.subs(Y,y)/rat)
    assert all(isinstance(u,S.Rational)for u in rhs)
    row,pv=M.gauss_jordan_solve(S.Matrix(rhs))
    return [*G,list(row.subs(dict.fromkeys(pv,nfree)))],[*ys,y],len(pv),M.rank()
