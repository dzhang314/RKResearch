#!/usr/bin/env python3
"""Original wide-flag seventh and live undivided two-by-two return test."""
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace
import sys
p=Path(__file__).resolve().parents[1]/"dirk14-wide-w9-six-and-gates"
m=p/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="9eb585d930541619eeb6d9a2bcc27d14ffc544a02be6d5eedcf83823c7358437"
for l in m.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((p/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(p))
from frame import B,D,X,Z,I,ctx,d,dp,head,deltas,c,fit,hull,lins,rat,J,powv,Mx

center=(
"-0.05415334382818875269700907231363910658774460254247328278441913097222185469459952269765483464648795875242824984981438100",
"0.68105430948443314299854027700505015754382212228473564142650960562901659124510371760334624952271004381477993313389524712",
)
ctx.dps=280
r,u,z,v=map(d,("1/2","1/5","7/10","87/100"))

def raw(r,u,z,v,h,w,sign=1):
    H=head(r,u,z,h,v,sign)
    F,e,hw,t,S,den=deltas(H,w,Z,True)
    p=[F[0],F[2]-w*w*F[0]]
    return SimpleNamespace(H=H,F=F,tests=p,e=e,hw=hw,t=t,S=S,den=den,w=w,h=h,r=r,u=u,z=z,v=v)

def isolated():
    def ev(x):
        T=raw(r,u,z,v,c.var(x[0],0),c.var(x[1],1))
        return T,Mx([[v.v]for v in T.tests]),Mx([v.ds[:2]for v in T.tests])
    m=[B(t).mid()for t in center]
    R=B("1e-80").upper()
    _,F,G=ev(m)
    M=Mx([[x.mid()for x in r]for r in G.inv().tolist()])
    assert 0 not in M.det()
    H,Fbox,J0=ev([y+B(0,R)for y in m])
    W=Mx([[1,0],[0,1]])-M*J0
    assert all(sum((abs(t).upper()for t in v),B(0))<B("1e-4")for v in W.tolist())
    assert all(abs(t)<R/3 for t in M*F)
    assert all(0 in t for t in Fbox)
    assert B("-.0542")<H.h.v<B("-.0541") and B(".6810")<H.w.v<B(".6811")
    assert B("-.0287")<H.hw.v<B("-.0285")
    assert B(".102")<H.t.v<B(".104")
    assert B("-.0272")<H.den.v<B("-.0271") and B(".00021")<H.S.v<B(".00022")
    return H

def seventh(T):
    H=T.H
    Y,G,hh=H.Y+[T.w],H.G+[Z],H.h+[T.hw]
    A7=lins([powv(Y,j)for j in range(6)]+[G],H.tar(T.w,Z,T.hw)[:7])
    rows=[*H.A,A7]
    assert [len(a)for a in rows]==list(range(1,8))
    assert all(abs((a-b).v)>B(".018")for j,a in enumerate(Y)for b in Y[:j])
    assert all(abs(q.v)>B("1e-3")for q in hh[2:])
    features=[powv(Y,j)for j in range(6)]+[G]+[[x**j*y for x,y in zip(Y,hh)]for j in range(3)]
    assert len(features)==10
    for y,g,h,row in zip(Y,G,hh,rows):
        assert all(0 in (dp(row,q)-w).v and abs((dp(row,q)-w).v)<B("1e-15")
                   for q,w in zip(features,H.tar(y,g,h)))
    assert 0 in (A7[-1]-T.t).v
    return rows

def original_return(T):
    H=T.H
    Y,G,HH=H.Y+[T.w,I],H.G+[Z,-rat(1,6)],H.h+[T.hw]
    p=fit([Z,*Y[2:-1]],[Z,*HH[2:]])
    a=(X-1)*p
    hull7=hull([Z,I,*Y[2:-1]])
    b=(X*a-hull7*(X*a).quo(hull7)).cut(6)
    pair=[a,b]
    leftovers=[r-r[6]*X**6 for r in pair]
    g=G[-1]
    targets=[(H.R-H.Q)(I),(H.S-H.R)(I)]
    K=[[p[6],H.T(l)(I)-q]for p,l,q in zip(pair,leftovers,targets)]
    rhs=[-J(p)(I)-g*H.E(p)for p in leftovers]
    c6,h=lins(K,rhs)
    det=K[0][0]*K[1][1]-K[0][1]*K[1][0]
    A8=lins([powv(Y,j)for j in range(7)]+[G],H.tar(I,g,h)[:6]+[c6,g/2+h])
    HH.append(h)
    norm=H.tar(I,g,h)
    res=[dp(A8,[a**j*b for a,b in zip(Y,HH)])-norm[7+j]for j in range(3)]
    assert all(0 in (dp(A8,powv(Y,j))-norm[j]).v for j in range(6))
    assert 0 in (dp(A8,G)-norm[6]).v
    assert 0 in (res[1]-res[0]).v and 0 in (res[2]-res[1]).v
    return SimpleNamespace(det=det,h=h,F=res[0],self=A8[-1],c6=c6,Y=Y,G=G,H=HH,A=A8,comp=res,
                           p5=p)

def proof():
    T=isolated()
    seventh(T)
    print("Outward separated wide-flag seventh: all 70 original reads, h_w and true self live.")
    Q=original_return(T)
    assert B("-3.58")<Q.det.v<B("-3.57")
    assert B(".1878")<Q.h.v<B(".1881") and B(".1876")<Q.self.v<B(".1879")
    assert B(".3482")<Q.F.v<B(".3484")
    print("Original undivided return square live even without a guard on [Y^5]p5; both shifted marks checked.")
    print("Fixed returning Ah residual in (.3482,.3484), not an eighth. No scalar rule or width claim.")
    return T,Q
if __name__=="__main__":
    proof()
