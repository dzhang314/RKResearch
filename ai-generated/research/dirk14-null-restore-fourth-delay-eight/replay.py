"""Outward nested root certificate for a true eighth after four diffuse rows."""
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, prod
import sys
from pathlib import Path
import runpy
from types import SimpleNamespace

from flint import arb as A, arb_mat as Mat, arb_poly as Poly, ctx
from sympy import Rational as Q

ctx.dps=220
Z,I=A(0),A(1)
X=Poly([Z,I])
B=lambda x:A(str(x))
hull=Poly.from_roots
J=lambda p:p.integral()
moment=lambda p:J(p)(I)
RESEARCH=Path(__file__).resolve().parent.parent
H0=runpy.run_path(str(RESEARCH/"dirk14-null-restore-fourth-delay"/"replay.py"))["exact"]()
sys.path.insert(0,str(RESEARCH/"dirk14-nine-old-latest-clean-restore"))
import core
from poly import ev as old_ev



def sign(t):
    return 1 if t>0 else -1 if t<0 else 0


def nz(t):
    assert sign(t), t
    return t


def dot(a,b):
    return sum((u*v for u,v in zip(a,b)),Z)


def sol(M,b):
    M=Mat(M)
    nz(M.det())
    return list(M.solve(Mat([[u] for u in b])))


def root(p,lo,hi,digits=95):
    l,r=Q(lo),Q(hi)
    sl=sign(p(B(l)))
    assert sl*sign(p(B(r)))==-1,(lo,hi,p(B(l)),p(B(r)))
    while r-l>Q(1,10**digits):
        d=(l+r)/2
        sg=sign(p(B(d)))
        assert sg, (d,p(B(d)))
        if sg==sl:
            l=d
        else:
            r=d
    t=B(l).union(B(r))
    nz(p.derivative()(t))
    return t


def lift(p,t,eps):
    u=t+A(0,B(eps).upper())
    assert sign(p(u.lower()))*sign(p(u.upper()))==-1,(p,u)
    nz(p.derivative()(u))
    return u


def sep(u,eps="0"):
    for j,t in enumerate(u):
        for s in u[:j]:
            assert abs(t-s)>B(eps),(t,s)


def quot(p,t):
    n=len(p)-1
    return Poly([sum(p[j]*t**(j-i-1) for j in range(i+1,n+1)) for i in range(n)])


vv=root(Poly([B(a) for a in reversed(H0.pol.all_coeffs())]),".938",".939",175)


def value(f):
    t=Z
    for g in f.to_list():
        t=t*vv+B(g)
    return t


def pol(f):
    return Poly([value(t) for t in reversed(f.to_dense())])


def get_head():
    R=H0
    Y,G,H=([value(v) for v in a] for a in (R.Y,R.G,R.H))
    nodes,ph=([value(v) for v in a] for a in (R.nodes,R.ph))
    L=pol(R.C);nz(L[3])
    la=value(R.la)
    P,Q0,C,R0=map(pol,(R.P,R.Q0,R.C,R.R))
    p0,p1,V0,V1=map(pol,(R.p0,R.p1,R.V0,R.V1))
    rows=[[value(v) for v in row] for row in R.rows]
    ell=[y/(h*prod(nz(y-t) for j,t in enumerate(nodes) if j!=i))
         for i,(y,h) in enumerate(zip(nodes,ph))]
    sm=[dot(ell,[y**j for y in nodes]) for j in range(6)]
    return SimpleNamespace(Y=Y,G=G,H=H,nodes=nodes,ph=ph,rows=rows,la=la,P=P,
                           Q=Q0,C=C,R=R0,p0=p0,p1=p1,V0=V0,V1=V1,sm=sm)


HEAD=get_head()
J6=[B(q) for q in ("4/429","-24/143","150/143","-40/13","60/13","-24/7","1")]
momj=[sum(J6[j]*comb(j,k) for j in range(k,7))*(-1)**k/(k+1) for k in range(7)]
oldtube=(".1930",".1944")
etatube=(".638",".641")
ftubes=[(".060",".065"),(".216",".225"),(".278",".295"),(".934",".944")]


def old_poly(a):
    l=(7*a*a-7*a+2)/210
    la=a**5*(2*a*a-7*a+7)/210
    return Poly([c*(la-l*a**(k+1)) for k,c in enumerate(momj)])


def scalar(a,s):
    xb=1-s
    xa=1-a*s
    assert 0<xa<xb<I
    sep([Z,xa,xb,I])
    W=X*hull([xa,xb,I])
    mv=[moment(W*X**j) for j in range(10)]
    M=Mat([[mv[i+j] for j in range(4)] for i in range(4)])
    nz(M.det())
    U=M.inv()
    c0=list(U*Mat([[-t] for t in mv[4:8]]))
    cc4,cc5=(-mv[i+4]-dot(c0,mv[i:i+4]) for i in (4,5))
    cf=list(U.transpose()*Mat([[v] for v in mv[4:8]]))
    cg=list(U.transpose()*Mat([[v] for v in mv[5:9]]))
    m=HEAD.sm
    A0=Poly([v*w for v,w in zip(cf,m)]+[-m[4]])
    A1=Poly([v*w for v,w in zip(cg,m)]+[Z,-m[5]])
    return SimpleNamespace(W=W,c0=c0,U=U,ca=nz(cc4),q=cc5*A0-cc4*A1,A0=A0,st=xa,xb=xb)


def attach(data,e):
    a=nz(data.ca/nz(data.A0(e)))
    b=list(data.U*Mat([[a*t*e**i] for i,t in enumerate(HEAD.sm[:4])]))
    L=Poly([x+y for x,y in zip(data.c0,b)]+[I])
    site=[e*t for t in HEAD.nodes]
    return L,a,site,hull(site)


def eighth(W,L,E,e,al,t):
    mo=nz(moment(W*E*quot(L,t)))
    h=nz(t*e**3*al/mo)
    y=t/nz(e)
    P=HEAD
    e0,e1=h-P.p0(y),y*h-P.p1(y)
    v0,v1=h*P.V0(y)-J(P.p0)(y),h*P.V1(y)-J(P.p1)(y)
    return v0*e1-v1*e0,v0,nz(e0),y,h


def point(a):
    s=root(old_poly(a),*oldtube,132)
    f=scalar(a,s)
    e=root(f.q,*etatube,103)
    L,al,S,E=attach(f,e)
    t=root(L,*ftubes[2],75)
    return s,e,t,eighth(f.W,L,E,e,al,t)[0]


@cache
def parts(n,k=1):
    if not n:
        return [()]
    return [(j,*p) for j in range(k,n+1) for p in parts(n-j,j)]


def low_rank(rows):
    if not rows:
        return 0
    rows=[list(row) for row in rows]
    rank=0
    for j in range(len(rows[0])):
        pts=[i for i in range(rank,len(rows)) if sign(rows[i][j])]
        if not pts:
            continue
        i=max(pts,key=lambda i:float(abs(rows[i][j]).lower()))
        rows[rank],rows[i]=rows[i],rows[rank]
        for k in range(rank+1,len(rows)):
            d=rows[k][j]/rows[rank][j]
            for l in range(j+1,len(rows[k])):
                rows[k][l]-=d*rows[rank][l]
        rank+=1
        if rank==len(rows):
            break
    return rank


def old_guard(a,s,fs):
    # Same exact generic old two-variable identities, but this new box needs
    # its own actual denominator, rooted rank and copy checks.
    z0=(-2400*a**8-8070*a**7+20505*a**6-13198*a**5+1112*a**4
        +1736*a**3-609*a*a+60*a)
    z1=(4800*a**8+16520*a**7-46760*a**6+45900*a**5-30292*a**4
        +17166*a**3-6856*a*a+1458*a-120)
    z2=(-15360*a**7+29780*a**6-22498*a**5+10027*a**4-4010*a**3
        +1283*a*a-174*a)
    z=root(Poly([z0,z1,z2]),"1.54","1.555",34)
    sep([Z,B("1/4"),B("1/2"),B("3/4"),I,B("-1"),a,z])
    D=lambda x:(32*a*a-32*a+7)*x-16*a*a+15*a-3
    H=lambda x:x*(x-a)*(3*x*x-2*(a+1)*x+a)/(6*nz(D(x)))
    u,h=nz(H(-I)),nz(H(z))
    for v in [3*a+5,170*a*a-165*a+36,3*a-2,16*a-5]:
        nz(v)
    nz(Poly(momj)(s))
    sig=(hull([Z,I,a])**2).derivative()
    for t in fs:
        nz(sig((1-t)/s))
    f,(M,c,hj,T,R,et,er,k,late,_)=core.model(
        [u,z,h],-I,a,B,sign,lambda x:float(abs(x).lower()))
    assert all(0 in x for x in f) and 0 in late
    nz(k[0])
    cs,hs=[*map(B,c),z],[*map(B,hj),h]
    ft=[[t**j for j in range(6)]+[g,g*t] for t,g in zip(cs,hs)]
    d=Mat(ft).inv()
    vals=[z**(j+1)/(j+1)+h*old_ev(T[j],z)+(et*h*h if j==5 else Z)
          for j in range(6)]+[h*old_ev(r,z) for r in R[:2]]
    M += [sol(list(map(list,zip(*ft))),vals)]
    for row,t,g in zip(M,cs,hs):
        assert all(0 in dot(row,[x**j for x in cs])-t**(j+1)/(j+1)-g*old_ev(T[j],t)
                   -(et*g*g if j==5 else Z) for j in range(6))
        assert all(0 in dot(row,[w*x**j for w,x in zip(hs,cs)])-g*old_ev(R[j],t)
                   -(er*g*g if j==2 else Z) for j in range(3))
    dec=lambda v:[dot([d[i,j] for j in range(8)],v) for i in range(6)]
    for k in (0,5):
        for j in range(8):
            assert 0 in sum(d[i,j]*cs[k]**i for i in range(6))-(I if j==k else Z)
            assert 0 in sum(d[i,j]*cs[k]**(i+1)/(i+1) for i in range(6))-(M[k][j] if j<=k else Z)

    sg=Poly(dec([g*t*t for g,t in zip(hs,cs)]))
    nz(sg[5])
    assert all(0 in (sg-sig*(sg[5]/sig[5]))[j] for j in range(6))
    dims=[[] for _ in range(9)]
    z7,z8=[],[]
    lev=[[]]; gs, acts=[],[]
    for n in range(1,9):
        lev.append([])
        for part in parts(n-1):
            choices=[combinations_with_replacement(lev[d],part.count(d))
                     for d in sorted(set(part))]
            for it in product(*choices):
                ch=[k for c in it for k in c]
                g=n*prod(gs[k] for k in ch)
                pure=I*n/g
                y=[prod((acts[k][i] for k in ch),start=I) for i in range(8)]
                dims[n].append([u-pure*t**(n-1) for u,t in zip(y,cs)])
                decy=dec(y)
                pp=Poly([Z]*(n-1)+[pure])-Poly(decy)
                if n<=5:
                    assert all(0 in x for x in pp)
                if n in (6,7,8) and max(part,default=0)<=6:
                    if n==6:
                        assert all(0 in (pp-sig*(pp[5]/sig[5]))[i] for i in range(6))
                    if n<=7:
                        z7.append([pp[i] for i in range(7)])
                    z8.append([pp[i] for i in range(8)])
                    assert all(0 in pp(t) for t in (Z,I))
                lev[n].append(len(gs));gs.append(g)
                acts.append([dot(row,y) for row in M])
    assert len(gs)==200
    assert all(low_rank(sum(dims[1:n+1],[]))>=k for n,k in [(5,2),(6,3),(7,5)])
    assert low_rank(z7)>=4 and low_rank(z8)>=6
    assert any(sign(Poly(u)(a)) for u in z7)
    return z


def main(lo="2.174",hi="2.175"):
    lo,hi=Q(lo),Q(hi)
    slo,shi=sign(point(B(lo))[-1]),sign(point(B(hi))[-1])
    assert slo*shi==-1,(lo,hi,point(B(lo)),point(B(hi)))
    for _ in range(172):
        m=(lo+hi)/2
        sg=sign(point(B(m))[-1])
        assert sg
        if sg==slo:
            lo=m
        else:
            hi=m
    a=B(lo).union(B(hi)); a0=B((lo+hi)/2)
    p0=old_poly(a0)
    s0=root(p0,*oldtube,132)
    s=lift(old_poly(a),s0,"1e-46")
    f,f0=scalar(a,s),scalar(a0,s0)
    e0=root(f0.q,*etatube,103)
    e=lift(f.q,e0,"1e-27")
    L,al,S,E=attach(f,e);L0,*_=attach(f0,e0)
    fill=[lift(L,root(L0,*tube,75),"1e-14") for tube in ftubes]
    # These selected branches are unique on common brackets for every a.
    for tube,t in zip([oldtube,etatube,*ftubes],[s,e,*fill]):
        assert B(tube[0])<t.lower() and t.upper()<B(tube[1])
    for end, sg in ((lo,slo),(hi,shi)):
        es,ee,et,ef=point(B(end))
        assert s.contains(es) and e.contains(ee) and fill[2].contains(et)
        assert sign(ef)==sg
    XX=[Z,I,f.xb,f.st,*S,*fill]
    sep(XX,".02")
    O=f.W*E*L
    assert 0 in moment(O)
    weights=[moment(quot(O,t))/prod(nz(t-u) for j,u in enumerate(XX) if j!=k)
             for k,t in enumerate(XX)]
    assert all(abs(t)>B(".001") for t in weights),weights
    for k in range(14):
        assert 0 in dot(weights,[t**k for t in XX])-I/(k+1)
    for y,h,t in zip(HEAD.nodes,HEAD.ph,S):
        assert 0 in t*e**3*al-h*moment(quot(O,t))
    d14=nz(moment(O*X))
    for t in [f.st,*fill]:
        nz(moment(quot(O,t)))
    oldz=old_guard(a,s,[t for j,t in enumerate(fill)if j!=2])
    eq,v,e00,y,h=eighth(f.W,L,E,e,al,fill[2])
    assert 0 in eq
    d=nz(v/e00)
    fout=[[t**j for t in HEAD.Y]for j in range(6)]+[HEAD.G]
    rhs=[y,y**2/2,y**3/3,y**4/4+HEAD.la*h,y**5/5+HEAD.P(y)*h,
         y**6/6+HEAD.C(y)*h,h]
    row=sol(fout,[t-d*c for t,c in zip(rhs,[y**j for j in range(6)]+[Z])])+[d]
    Y,G,H=[*HEAD.Y,y],[*HEAD.G,Z],[*HEAD.H,h]
    inputs=[[t**j for t in Y]for j in range(6)]+[G,H,[t*v for t,v in zip(Y,H)]]
    def targets(t,g,k):
        return [t,t**2/2,t**3/3+g,t**4/4+3*g/2+HEAD.la*k,t**5/5+9*g/5+HEAD.P(t)*k,
                t**6/6+2*g+HEAD.C(t)*k,g/2+k,HEAD.Q(t)*k,HEAD.R(t)*k]
    assert all(0 in dot(row,f)-v for row,x,g,h in zip([*HEAD.rows,row],Y,G,H)
               for f,v in zip(inputs,targets(x,g,h)))
    print("strict true scalar/eighth brackets at a≈",a.str(16,radius=False))
    print("old scale, normalized late scale, selected physical eighth:",
          *(t.str(16,radius=False) for t in (s,e,fill[2])))
    print("old extension z, true eighth height, true eighth diagonal:",
          *(t.str(16,radius=False) for t in (oldz,h,d)))
    print("13 live scalar masses, gap > .02, degree through 13; 72 actual late low reads")
    print("moving old bank: live pivots, 200 rooted enclosures, projected and shallow ranks")
    print("same scalar order-15 quadrature error:",(-d14).str(16,radius=False))
    return SimpleNamespace(a=a,s=s,e=e,f=f,L=L,al=al,S=S,E=E,fill=fill,weights=weights,Y=Y,G=G,H=H,
                           rows=[*HEAD.rows,row],oldz=oldz)

if __name__=="__main__":
    main()
