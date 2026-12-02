#!/usr/bin/env python3
"""Exact augmented origin opening, late ghost norm and true fifth fit."""
from ast import For, Module, parse
from itertools import combinations, permutations
from math import prod
from pathlib import Path
from os import environ, pathsep
from hashlib import sha256
from sys import argv, path
from types import ModuleType

assert argv[1:] in ([], ['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
def load(suffix,key):
    name,expected=next((n,h) for n,h in pins.items() if n.endswith(suffix))
    folder=next(r/name for r in roots if (r/name/'SHA256SUMS').is_file() and
                sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==expected)
    source=folder/'gate.py'
    G=parse(source.read_text(),filename=str(source))
    assert isinstance(G.body[-1],For) and not any(isinstance(n,For) for n in G.body[:-1])
    obj=ModuleType(key)
    obj.__file__=str(source)
    path.insert(0,str(folder))
    exec(compile(Module(body=G.body[:-1],type_ignores=G.type_ignores),str(source),"exec"),obj.__dict__)
    path.pop(0)
    return obj

S=load('-straddle-solitary-gap-exclusion','solitary_origin')
A,E,RR=S.A,S.E,S.RR
M=load('-straddle-monic-opening','monic_origin')
T=load('-straddle-second-tap','second_origin')

def monic(a,b,c,r):
    h=E.div(b**3*(b-2*a)*(c-a),12*(b-c)*(b-E.div(a,2)))
    d=E.div(b**3,6)
    assert h and d and (h-d)%p
    eq,R,RL,RP=M.new_R(a,b,c,r)
    assert len(R)==17
    f=R
    for u in (0,0,0,h,d,d,d):f=M.factor_x(f,u)
    assert len(f)==10 and all(E.at(f,u) for u in (0,h,d))
    P0=eq(M.E.H((0,)),M.E.H((0,1)))[0].a
    P1=eq(M.E.H((1,)),M.E.H((0,1)))[0].a
    P2=eq(M.E.H((2,)),M.E.H((0,1)))[0].a
    atc=lambda q,k:q[k] if k<len(q) else 0
    topmix=E.div(atc(P2,1)-2*atc(P1,1)+atc(P0,1),2)
    assert atc(P0,1) and topmix
    vh=eq(M.E.H((h,)),M.E.H((0,1)))[0].a
    assert len(vh)==2 and all(vh)
    y0=E.div(-vh[0],vh[1])
    eh=M.plain(eq(h,y0)[1])
    assert eh
    pp=[M.plain(eq(x,0)[0]) for x in (0,1,2)]
    assert not pp[0]
    v=E.div(pp[2]-2*pp[1],2)
    yzero=E.div(v-pp[1],v)
    assert E.at(f,yzero)
    assert M.gcd(M.gcd(f,RL),RP)==(1,)
    q=M.E.row((a,b,c,r),tuple(E.div(r**(k+1),k+1) for k in range(1,5)))
    ee=E.div(a**3,6)
    xx=E.div(-ee*q[0]*(c-a),q[1]*(c-b))
    yy=E.div(ee*q[0]*(b-a),q[2]*(c-b))
    rz=M.plain(eq(xx,yy)[0])
    assert rz
    return E.sc(f,E.inv(f[-1])),(f[-1],atc(P0,1),topmix,eh,E.at(f,yzero),rz)

def addprod(rs,q,p):
    for i,v in enumerate(q):rs[i]=rs[i]*v%p
def coeffs(f):
    return tuple(f[i] for i in range(f.degree()+1))
def powerrow(K,ts):
    """Moment inverse with RHS basis: FLINT/cardinal vs stdlib Gaussian."""
    v=tuple(K(0) for _ in ts)
    rows=tuple(A.row(K,ts,v[:i]+(K(1),)+v[i+1:]) for i in range(len(ts)))
    return tuple(zip(*rows))
def solve(M,rhs):
    return tuple(sum(v*w for v,w in zip(row,rhs)) for row in M)
def cmp(K,R,ts,ds):
    x=R([K(0),K(1)])
    ms=[]; l4=l5=None
    for i,t in enumerate(ts):
        delta=ds[i]
        rhs=[t**2/2]
        if i>=1:rhs.append(t**3/3+delta)
        if i>=2:rhs.append(t**4/4+delta*A.interp(ts[:2],l4,t))
        if i>=3:rhs.append(t**5/5+delta*A.interp(ts[:3],l5,t))
        ms.append(A.row(K,ts[:i+1],tuple(rhs)))
        if i==1:l4=tuple((sum(t**3*a for t,a in zip(ts,row))-u**4/4)/d for row,u,d in zip(ms,ts,ds))
        if i==2:l5=tuple((sum(t**4*a for t,a in zip(ts,row))-u**5/5)/d for row,u,d in zip(ms,ts,ds))
    H,K1=(A.interp(ts[:k+2],tuple(sum(t**k*d*a for t,d,a in zip(ts,ds,row))/u
                for row,u in zip(ms,ds)),x) for k in range(2))
    L4=A.interp(ts[:2],l4,x)
    L5=A.interp(ts[:3],l5,x)
    W=tuple(sum(t**5*a for t,a in zip(ts,row)) for row in ms)
    D=tuple(sum(t**2*d*a for t,d,a in zip(ts,ds,row)) for row in ms)
    return x,H,K1,L4,L5,W,D
def data(K,R,ts,ds,ind):
    x,H,K1,L4,L5,W,D=cmp(K,R,ts,ds)
    proper=tuple(ts[i] for i in ind)
    P3=prod(x-t for t in proper)
    L0=A.interp(proper,tuple((W[i]-ts[i]**6/6)/ds[i] for i in ind),x)
    Q0=A.interp(proper,tuple(D[i]/ds[i] for i in ind),x)
    row=A.row(K,ts,(K(0),K(1),L4,L5))
    V,U,W=(sum(s**j*d*g for s,d,g in zip(ts,ds,row)) for j in range(3))
    G0=K1-x*H-U+x*V
    if not direct:
        s1,s2,s3=(sum(prod(v) for v in combinations(ts,k)) for k in (1,2,3))
        J0=L0-s1*L5+s2*L4-s3
    else:
        hull=x*prod(x-t for t in ts)
        J0=L0+sum(hull[k]*v for k,v in zip(range(1,5),(K(0),K(1),L4,L5)))
    A0=Q0-W+x*(U-K1)
    assert J0.degree()<=2 and A0.degree()<=3 and G0.degree()<=3
    return x,H,K1,L4,L5,P3,L0,Q0,G0,J0,A0

def zquot(K,R,zpoly):
    """A tower over K. FLINT polynomials or exact independent RR.Poly."""
    zero=K(0)
    d=zpoly.degree()
    assert d>=1 and zpoly[d]==K(1)
    class Q:
        degree=d
        def __init__(self,v=0):
            if isinstance(v,Q): self.v=v.v; return
            if not isinstance(v,(tuple,list)): v=(v,)
            w=R([t if isinstance(t,type(zero)) else K(t) for t in v])
            self.v=w.rem(zpoly) if direct else w%zpoly
        @classmethod
        def raw(cls,p):
            t=object.__new__(cls)
            t.v=p.rem(zpoly) if direct else p%zpoly
            return t
        def __add__(self,b):return Q.raw(self.v+Q(b).v)
        __radd__=__add__
        def __neg__(self):return Q.raw(-self.v)
        def __sub__(self,b):return Q.raw(self.v-Q(b).v)
        def __rsub__(self,b):return Q.raw(Q(b).v-self.v)
        def __mul__(self,b):return Q.raw(self.v*Q(b).v)
        __rmul__=__mul__
        def __eq__(self,b):return self.v==Q(b).v
        def __bool__(self):return self.v!=R([zero])
        def __pow__(self,k):
            assert k>=0
            a=Q(self); w=Q(1)
            while k:
                if k&1:w=w*a
                k//=2
                if k:a=a*a
            return w
    return Q

def qmat(K,v):
    """Multiplication matrix of a tower element; direct division-free determinant."""
    Q=type(v)
    z=Q([K(0),K(1)])
    d=Q.degree
    cols=[]
    for j in range(d):
        t=(v*z**j).v
        cols.append(tuple(t[i] for i in range(d)))
    return tuple(zip(*cols))
def expansion(K,F,G,m,n):
    zero=K(0)
    assert len(F)<=m+1 and len(G)<=n+1
    F=(zero,)*(m+1-len(F))+tuple(reversed(F))
    G=(zero,)*(n+1-len(G))+tuple(reversed(G))
    return tuple((zero,)*i+F+(zero,)*(n-1-i) for i in range(n))+tuple(
           (zero,)*i+G+(zero,)*(m-1-i) for i in range(m))
def subdet(K,rows):
    n=len(rows)
    v=[K(1)]+[K(0)]*((1<<n)-1)
    for mask in range(1,1<<n):
        r=mask.bit_count()-1
        bits=[i for i in range(n) if mask>>i&1]
        v[mask]=sum((-1)**(r-k)*rows[r][i]*v[mask^(1<<i)] for k,i in enumerate(bits))
    return v[-1]
def qnorm(K,v):
    rows=qmat(K,v)
    if direct:return subdet(K,rows)
    rows=[list(row) for row in rows]
    value=K(1)
    for j in range(len(rows)):
        u=next((i for i in range(j,len(rows)) if rows[i][j]!=K(0)),None)
        if u is None:return K(0)
        if u!=j:rows[u],rows[j],value=rows[j],rows[u],-value
        aj=rows[j][j]
        value*=aj
        for i in range(j+1,len(rows)):
            v=rows[i][j]/aj
            rows[i]=[a-v*b for a,b in zip(rows[i],rows[j])]
    return value

def quotient_linear(K,cs,z):
    """Synthetic X-z division using coefficients of the independent X."""
    d=len(cs)-1
    out=[K(0)]*d
    for i in range(d-1,-1,-1):
        out[i]=cs[i+1]+(out[i+1]*z if i+1<d else K(0))
    assert cs[0]+z*out[0]==K(0)
    return tuple(out)

def evaluate(cs,z):
    out=z*0
    K=type(z)
    for u in reversed(cs):out=out*z+K(u)
    return out
def geom_gates(K,R,ts,ds,rest,xH,degree,regular):
    x,H,K1,L4,L5,P3,L0,Q0,G0,J0,A0=xH
    dz=G0.degree()
    assert dz==(3 if regular else 2)
    zpoly=G0*(K(1)/G0[dz])
    if not direct:
        guard=A.syl(K,zpoly,P3,dz,3)
    else:
        guard=A.syl(K,zpoly,P3,dz,3)
    assert guard!=K(0)
    Q=zquot(K,R,zpoly)
    z=Q((0,1))
    pz=evaluate(coeffs(P3),z)
    jz=evaluate(coeffs(J0),z)
    az=evaluate(coeffs(A0),z)
    # Numerators of the two cleared calibrated comparisons, X-z exact.
    if direct:
        j=[jz*(-Q(P3[i]))+pz*Q(J0[i]) for i in range(4)]
        g=[pz*(Q(A0[i])-z*Q(G0[i]))-az*Q(P3[i]) for i in range(4)]
    else:
        j=[pz*Q(J0[i])-Q(P3[i])*jz for i in range(4)]
        g=[pz*Q(A0[i])-Q(P3[i])*az-z*pz*Q(G0[i]) for i in range(4)]
    J,G=quotient_linear(Q,j,z),quotient_linear(Q,g,z)
    v=qnorm(K,subdet(Q,expansion(Q,J,G,2,2)))
    assert v!=K(0)
    winf=K(1)
    if not regular:
        winf=A.syl(K,G0,-J0,2,2)
        assert winf!=K(0)
        return (A.norm(winf,degree),A.norm(guard,degree),A.norm(v,degree)),()
    nv=[]
    for s in rest:
        # Scale by P3(z), already known to be a unit, instead of dividing.
        L6s=pz*Q(L0(s))-Q(P3(s))*jz
        K2s=pz*Q(Q0(s))-Q(P3(s))*az
        k1=Q(K1(s)); h=Q(H(s))
        nodes=ts+(s,)
        M5=powerrow(K,nodes)
        C0=(s**2/2,s**3/3,s**4/4,s**5/5,s**6/6)
        Z0=tuple(pz*Q(v) for v in solve(M5,C0))
        Z1=solve(tuple(tuple(Q(t) for t in row) for row in M5),
            (Q(0),pz,pz*Q(L4(s)),pz*Q(L5(s)),L6s))
        f=[]; ss=Q(s)
        for j,target in enumerate((pz*(k1-z*h),K2s-z*pz*k1)):
            ws=[Q(d*t**j)*(Q(t)-z) for t,d in zip(ts,ds)]
            f.append((sum(u*vv for u,vv in zip(ws,Z0)),
                      sum(u*vv for u,vv in zip(ws,Z1))+ss**j*(ss-z)*Z0[-1]-target,
                      ss**j*(ss-z)*Z1[-1]))
        w=qnorm(K,subdet(Q,expansion(Q,*f,2,2)))
        assert w!=K(0)
        nv.append(A.norm(w,degree))
    return (A.norm(winf,degree),A.norm(guard,degree),A.norm(v,degree)),tuple(nv)

def fifth(K,R,ts,ds,s,xH):
    x,H,K1,L4,L5,*_=xH
    D=A.interp((K(0),)+ts,(K(0),)+ds,x)
    _,p1,p2,p3,p4=(D[i] for i in range(5))
    assert p4!=K(0)
    LD=p2+p3*L4+p4*L5
    IP=sum(D[i]*s**(i+1)/(i+1) for i in range(1,5))
    IYP=sum(D[i]*s**(i+2)/(i+2) for i in range(1,5))
    As=(K1(s)-s*H(s)-p1-p2*L4(s)-p3*L5(s)+s*LD(s))/p4
    Bs=(s*IP-IYP)/p4
    r0=(s**2/2,s**3/3,s**4/4,s**5/5,s**6/6+Bs)
    r1=(K(0),K(1),L4(s),L5(s),As)
    if not direct:
        d0=A.row(K,ts+(s,),r0)[-1]
        d1=A.row(K,ts+(s,),r1)[-1]
        q=(IP-d0*D(s),d0-d1*D(s)-(H(s)-LD(s)),d1)
    else:
        # Recompute from the actual first signed reading at three independent
        # evaluations using five normalized literal ordinary stage taps.
        def get(u):
            rhs=tuple(v+u*w for v,w in zip(r0,r1))
            T=A.row(K,ts+(s,),rhs)
            return sum(t*d for t,d in zip(T,ds+(u,)))-u*H(s)
        z,u,v=(get(K(j)) for j in (0,1,-1))
        q=(z,(u-v)/2,(u+v)/2-z)
    assert all(v!=K(0) for v in (p4,q[0],q[2],q[1]**2-4*q[2]*q[0]))
    return q,tuple((p4,q[2],q[0],q[1]**2-4*q[2]*q[0]))

for p in (202751,202987):
    A.p=M.p=T.p=p
    labels=E.set_prime(p,direct)
    assert labels==M.E.set_prime(p,direct)
    RR.init(E,p,(0,1))
    augmented=labels+(1,)
    counts=[0]*5
    prods=[[1]*n for n in (4,6,3,3,1,4)]
    for a,b in permutations(augmented,2):
        assert (b-2*a)%p and (2*b-a)%p
    for ts0 in permutations(augmented,4):
        if 1 not in ts0:continue
        a,b,c,r=ts0; counts[0]+=1
        addprod(prods[0],T.calc(*map(T.raw,ts0)),p)
        m,d0=monic(*ts0)
        addprod(prods[1],d0,p)
        # Both exact pure families are removed before any finite-field lifting.
        u,v=(S.special(a,b,j) for j in (1,2))
        assert len({0,E.div(b**3,6),E.div(b**3*(b-2*a)*(c-a),12*(b-c)*(b-E.div(a,2))),u,v})==5
        for w in (u,v,v):
            m,rem=RR.quotrem(m,(-w,1))
            assert not rem
        assert len(m)==7 and m[-1]==1 and E.at(m,u) and E.at(m,v)
        for j,w in enumerate((u,v),1):
            for K,R,ts,ds,d in S.openings(*ts0,(-w,1)):
                assert d==1 and tuple(ts[0]**(3-j)*t**j/6 for t in ts)==ds
                info=data(K,R,ts,ds,tuple(i for i,t in enumerate(ts0) if t!=1))
                assert info[-3]==R([K(0),K(0),-K(1)/(6*j)])
                rest=tuple(K(y) for y in labels if y not in ts0)
                z,_=geom_gates(K,R,ts,ds,rest,info,d,False)
                counts[1]+=1
                addprod(prods[2],z,p)
        for K,R,ts,ds,d in S.openings(*ts0,m):
            ind=tuple(i for i,t in enumerate(ts0) if t!=1)
            rest=tuple(K(y) for y in labels if y not in ts0)
            info=data(K,R,ts,ds,ind)
            v,w=geom_gates(K,R,ts,ds,rest,info,d,True)
            addprod(prods[3],v,p)
            addprod(prods[4],(prod(w)%p,),p)
            counts[2]+=d; counts[3]+=len(w)*d
            for s in rest:
                q,z=fifth(K,R,ts,ds,s,info)
                addprod(prods[5],tuple(A.norm(f,d) for f in z),p)
                counts[4]+=d
    assert counts==[480,960,1440,4320,4320]
    print(p,'weighted-origin actual fourth/late-exterior/fifth counts',*counts,flush=True)
    for label,o in zip(('zero-first','monic','degree-two ghost (infinity, pole, finite)',
        'degree-three ghost (infinity, pole, finite)','one-late actual fifth','no-late actual fifth'),prods):
        print(label,*o,flush=True)
