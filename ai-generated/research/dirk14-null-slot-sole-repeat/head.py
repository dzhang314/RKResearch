"""Literal earlier rows with the opposing repeat still entirely in the future."""
import sys
from pathlib import Path
from types import SimpleNamespace

R=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(R/"dirk14-null-restore-fourth-delay-moving-controls"))
from circuit import B,D,I,Z,X,dp,early,fit,guard,hull,moment,rat,solve
from scale_guard import literal,scaled,next_contact


def eighth(h,y,hw):
    t=literal(h)
    V0=h.Q+h.kap-h.T(h.p0)
    se=(hw*V0(y)-h.p0.J()(y))/(hw-h.p0(y))
    guard(se)
    mac=[[u**j for u in t.Y]for j in range(6)]+[t.G]
    rhs=t.cmds(y,Z,hw)[:7]
    aa=solve(mac,[q-se*v for q,v in zip(rhs,[y**j for j in range(6)]+[Z])])+[se]
    return [*t.Y,y],[*t.G,Z],[*t.H,hw],[*t.rows,aa]


def shift(r,v):
    # Evaluation of the affine interpolant at Y=1, through Y=0,r.
    return (I-I/r)*v[0]+v[1]/r


def actual_core():
    rp,up,vp,eps,_=scaled(rat(2,5),rat(15,8),1,-1)
    h=early(rp,up,vp,eps)
    yp=rat(4,9)
    hw=next_contact(h,yp,-1)
    Y,G,H,A=eighth(h,yp,hw)
    assert [len(t) for t in A]==list(range(1,9))
    kept=[0,2,3,4,5,6,7]
    clocks=[Y[i] for i in kept]
    p=[H[i]/2 if i==6 else H[i] for i in kept]
    rows=[]
    for i in kept:
        row=[A[i][j]*(2 if j==6 else 1)for j in kept if j<=i]
        if i==6:
            row=[v/2 for v in row]
            row[0]+=I/4
        rows.append(row)
    A0=[rows[0]]
    for row,h0 in zip(rows[1:],p[1:]):
        A0 += [[row[0]+6*h0*(1-1/rp),row[1]+6*h0/rp,*row[2:]]]
    Q=[6*(rp-1)*hp/rp**3 for hp in p]
    Xs=[x/rp for x in clocks]
    M=[[v/rp for v in row]for row in A0]
    columns=[[v**j for v in Xs]for j in range(6)]+[Q,[x*h for x,h in zip(Xs,Q)]]
    ids=(1,2,3,4)
    bases=[Xs[j] for j in ids]
    C=fit(bases,[(dp(M[i],columns[5])-Xs[i]**6/6)/Q[i]for i in ids])
    P=fit(bases[:2],[(dp(M[i],columns[4])-Xs[i]**5/5)/Q[i]for i in ids[:2]])
    R=fit(bases,[dp(M[i],columns[7])/Q[i]for i in ids])
    Qr=fit(bases[:2],[dp(M[i],Q)/Q[i]for i in ids[:2]])
    for row,x,h in zip(M,Xs,Q):
        tar=[x,x*x/2,x**3/3+h,x**4/4+3*h/2,x**5/5+h*P(x),
             x**6/6+h*C(x),h*Qr(x),h*R(x)]
        assert all(0 in (dp(row,p)-t).v for p,t in zip(columns,tar))
    return SimpleNamespace(y=Xs,q=Q,A=M,P=P,C=C,R=R,Q=Qr)


def lift(core,r):
    guard(r*(r-1)*(r-2))
    Y=[Z,I,*[r*z for z in core.y[1:]]]
    H=[Z,Z,*[q*r**3/(6*(r-1)) for q in core.q[1:]]]
    G=[Z,rat(1,6),*[Z]*6]
    for i,t in enumerate(Y):
        for v in Y[:i]:
            guard(t-v)
    rows=[[Z],[I/2,I/2]]
    for Ah,h0 in zip(core.A[1:],H[2:]):
        b=[r*t for t in Ah]
        b[0]-=6*h0*(1-1/r)
        b[1]-=6*h0/r
        rows.append([b[0],6*h0,*b[1:]])
    inds=(2,3,4,5)
    cols=[[v**i for v in Y]for i in range(6)]+[G,H,[t*h for t,h in zip(Y,H)]]
    P=fit([Y[j]for j in inds[:2]],
         [(dp(rows[i],cols[4])-Y[i]**5/5)/H[i]for i in inds[:2]])
    C=fit([Y[j]for j in inds],[(dp(rows[i],cols[5])-Y[i]**6/6)/H[i]for i in inds])
    R=fit([Y[j]for j in inds],[dp(rows[i],cols[8])/H[i]for i in inds])
    Q=fit([Y[j]for j in inds[:2]],[dp(rows[i],H)/H[i]for i in inds[:2]])
    lam=3*(r-1)*(r-2)
    def target(y,g,h):
        return [y,y*y/2,y**3/3+g,y**4/4+3*g/2+lam*h,y**5/5+rat(9,5)*g+P(y)*h,
                y**6/6+2*g+C(y)*h,g/2+h,Q(y)*h,R(y)*h]
    for row,y,g,h in zip(rows,Y,G,H):
        assert all(0 in (dp(row,p)-z).v for p,z in zip(cols,target(y,g,h)))
    assert len(rows)==8 and len(G)==8
    return SimpleNamespace(Y=Y,G=G,H=H,rows=rows,P=P,C=C,Q=Q,R=R,target=target,
                           L=lambda q:lam*q[3]+P*q[4]+C*q[5]-6*q(I))


def forced(z,h):
    W=X*hull(z)
    p=X*fit(z,[b/a for a,b in zip(z,h)])
    n=p[6]
    m=(p[5]-n*W[6])/n
    d=X-m
    f=(n*W-d*p).cut(5)
    C=fit(z[:4],[-f.J()(u)/a for u,a in zip(z[:4],h[:4])]).cut(3)
    assert all(0 in (C(u)*a+f.J()(u)).v for u,a in zip(z,h))
    L=(f*C-d*f.J()).quo(W,True).cut(1)
    t=-L[0]/(f[5]*C[3])
    hh=-f(t)/(t-m)
    guard(t*W(t)*hh)
    return t,hh,C,m,f


if __name__=="__main__":
    S=actual_core()
    r=rat(1,3)
    H=lift(S,r)
    t,hh,C,m,f=forced(H.Y[2:],H.H[2:])
    q0, hh0,*_=forced(S.y[1:],S.q[1:])
    formal=H.R-m*H.Q+H.L(f)
    assert all(0 in (C[j]-formal[j]).v for j in range(4))
    assert 0 in (t-r*q0).v and 0 in (hh-hh0*r**3/(6*(r-1))).v
    guard(t-1)
    print("transported exact distinct core: 56 actual scalar/marked reads")
    print("reinserted first trapezoid, no opposing repeat yet: 72 physical low reads")
    print("six normalized singleton clocks:",*[x.v.str(12)for x in H.Y[2:]])
    print("forced regular next clock and height, not a scalar attachment:",
          t.v.str(12),hh.v.str(12))
