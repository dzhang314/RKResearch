"""Actual seven old rows with one origin repeat and one proper repeat."""
from fractions import Fraction
import importlib.util
from pathlib import Path

import sympy as S
from sympy.polys.rings import ring

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location(
    "proper",HERE.parent/"dirk14-seven-old-two-proper-repeats-p4/replay.py")
base=importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)

r15=S.sqrt(15)
rdisc=S.sqrt(2352*r15+10369)
K=S.QQ.algebraic_field(r15,rdisc)
Z,O=K.zero,K.one
R,X=ring("X",K)
base.K,base.Z,base.O,base.R,base.X=K,Z,O,R,X
q,power,dot=base.q,base.power,base.dot
val,J,cards,row,solve,rank=base.val,base.J,base.cards,base.row,base.solve,base.rank


def literal():
    d=K.from_sympy(r15)
    l,r,s=(5-d)/10,(5+d)/10,q(1,2)
    hl=l**3/6
    hr=K.from_sympy((-3*rdisc+157+68*r15)/(2160*r15+8400))
    hs=-(5+d)*hr/4
    assert hr and hs and hl
    initial=[Z,l,r,s]
    r1=row([Z,l],l,hl,Z)
    r2=row([Z,l,r],r,hr,Z)
    L=(dot(r2,[Z,l**3,r**3])-r**4/4)/hr
    T3=R.from_dict({(0,):q(3,2)*l-l*(L-q(3,2)*l)/(r-l),
                   (1,):(L-q(3,2)*l)/(r-l)})
    J0=(r2[1]*hl+r2[2]*hr)/hr
    R0=R.from_dict({(0,):l/2-l*(J0-l/2)/(r-l),(1,):(J0-l/2)/(r-l)})
    r3=row(initial,s,hs,val(T3,s))
    assert dot(r3,[Z,hl,hr,hs])==hs*val(R0,s)
    M=base.prod(X-v for v in initial)
    # The exact left P5 quadrature is Gauss-3 with a zero aggregate origin tap.
    w=[J(p,O)for p in cards(initial)]
    assert w==[Z,q(5,18),q(5,18),q(4,9)]
    assert J(M,O)==J(X*M,O)==Z
    charge=w[2]*hr*val(M.diff(X),r)
    assert charge
    assert w[3]*hs*val(M.diff(X),s)==charge
    ho,hd=q(1,12),2*hl
    dl=hd-hl
    r4=row(initial,Z,ho,val(T3,Z))
    zz=(ho*val(R0,Z)-dot(r4,[Z,hl,hr,hs]))/ho
    r4=[r4[0]-zz,*r4[1:],zz]
    vv=charge/(ho*val(M.diff(X),Z))
    pp=(charge/val(M.diff(X),l)-w[1]*hl)/dl
    assert pp and vv
    end=[w[0]-vv,w[1]-pp,w[2],w[3],vv,pp,Z]
    c=[Z,l,r,s,Z,l,O]
    h=[Z,hl,hr,hs,ho,hd,Z]
    A=[[Z],r1,r2,r3,r4]
    ch=[x*v for x,v in zip(c,h)]
    target=-dot(end,[dot(a,ch)for a in A])/pp
    r5=row(initial,l,hd,val(T3,l))
    qh=hd*val(R0,l)-dot(r5,[Z,hl,hr,hs])
    qs=target-dot(r5,[Z,l*hl,r*hr,s*hs])
    tapl=qs/(l*dl)
    tap0=(qh-tapl*dl)/ho
    r5=[r5[0]-tap0,r5[1]-tapl,r5[2],r5[3],tap0,tapl]
    A += [r5,end]
    for i,(w,x,v) in enumerate(zip(A,c,h)):
        assert len(w)==i+1
        for j in range(4):
            target=x**(j+1)/(j+1)+v*(O if j==2 else val(T3,x) if j==3 else Z)
            assert dot(w,[power(z,j)for z in c])==target
        assert dot(w,h)==v*val(R0,x)
    assert all(dot(end,[power(x,j)for x in c])==O/(j+1)for j in range(6))
    assert all(not dot(end,[hc*power(x,j)for x,hc in zip(c,h)])for j in range(3))
    Q=[dot(w,[x**4 for x in c])-y**5/5 for w,y in zip(A,c)]
    S0=[dot(w,ch)for w in A]
    assert not dot(end,Q) and not dot(end,S0)
    feat=[[power(x,j)for j in range(5)]+[v,x*v]for x,v in zip(c,h)]
    assert rank(feat)==7
    D=lambda v:R.from_dict({(k,):u for k,u in enumerate(solve(feat,v)[:5])})
    for j in range(7):
        e=[O if i==j else Z for i in range(7)]
        dd=D(e)
        assert val(dd,Z)==e[0] and val(dd,O)==e[-1] and J(dd,O)==end[j]
    return c,h,A,D


def build():
    c,h,A,D=literal()
    bt,sz=base.trees(7)
    assert [len(p)for p in bt[1:]]==[1,1,2,4,9,20,48]
    ones=[O]*7
    st={():ones}
    p={():Fraction(1)}
    rr=[]
    for i in range(1,8):
        for t in bt[i]:
            if t:
                v=ones.copy();z=Fraction(1)
                for q0 in t:
                    v=[a*dot(b,st[q0])for a,b in zip(v,A)]
                    z*=p[q0]/sz[q0]
                st[t],p[t]=v,z
            f=X**(i-1)*K.convert(p[t])
            assert st[t][0]==val(f,Z) and st[t][-1]==val(f,O)
            e=f-D(st[t])
            if i<=5:assert not e
            rr.append([e.get((j,),Z)for j in range(7)])
        if i>=5: print("Through size",i,"pure decoder residual rank",rank(rr))
    print("Unfiltered 85 old rooted profiles: two actual weighted copies pure through seven.")
    print("Seven-old D4, true nonflat origin and proper repeats, live signed old splits.")


if __name__=="__main__":
    build()
