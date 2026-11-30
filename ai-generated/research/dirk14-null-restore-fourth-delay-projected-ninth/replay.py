"""Three actual projected high comparisons on the new delayed-repeat fixture."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from types import SimpleNamespace
import runpy

here=Path(__file__).resolve().parent.parent
S=runpy.run_path(str(here/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
with redirect_stdout(StringIO()):
    f=S["main"]()
X,A,I,Z,B,Q,Poly=(S[v] for v in ("X","A","I","Z","B","Q","Poly"))
dot,moment,sol,nz,hull,quo=(S[v] for v in ("dot","moment","sol","nz","hull","quot"))
# Tighten only the enclosure of the already certified branch.
root,lift,op,scalar,att,eighth=(S[v] for v in ("root","lift","old_poly","scalar","attach","eighth"))
oo,ee,tt=(S[v] for v in ("oldtube","etatube","ftubes"))
def branch(a):
    s=root(op(a),*oo,155)
    q=scalar(a,s)
    e=root(q.q,*ee,125)
    L,al,_,E=att(q,e)
    w=root(L,*tt[2],106)
    return q,s,e,w,eighth(q.W,L,E,e,al,w)[0]

def tighter():
    lo=Q(str(f.a.lower().fmpq()))
    hi=Q(str(f.a.upper().fmpq()))
    sign=S["sign"];slo,shi=sign(branch(B(lo))[-1]),sign(branch(B(hi))[-1])
    assert slo*shi==-1
    for _ in range(96):
        m=(lo+hi)/2;sg=sign(branch(B(m))[-1]);assert sg
        if sg==slo:
            lo=m
        else:
            hi=m
    F=B(lo).union(B(hi));A0=B((lo+hi)/2)
    q0,s0,e0,*_=branch(A0)
    assert f.a.contains(F)
    ss=lift(op(F),s0,"1e-72")
    q=scalar(F,ss)
    e=lift(q.q,e0,"1e-55")
    L,al,_,E=att(q,e)
    L0,*_=att(q0,e0)
    fill=[lift(L,root(L0,*t,101),"1e-38") for t in tt]
    for end, sgn in ((lo,slo),(hi,shi)):
        _,st,et,wt,re=branch(B(end))
        assert ss.contains(st) and e.contains(et) and fill[2].contains(wt)
        assert sign(re)==sgn
    assert f.s.contains(ss) and f.e.contains(e)
    assert all(a.contains(b) for a,b in zip(f.fill,fill))
    er,ve,ex,y,h=eighth(q.W,L,E,e,al,fill[2]);assert 0 in er
    H0=S["HEAD"];diag=nz(ve/ex)
    yys=[*H0.Y,y];gs=[*H0.G,Z];hs=[*H0.H,h]
    mac=[[t**j for t in H0.Y]for j in range(6)]+[H0.G]
    rhs=[y,y*y/2,y**3/3,y**4/4+H0.la*h,y**5/5+H0.P(y)*h,y**6/6+H0.C(y)*h,h]
    row=sol(mac,[g-diag*t for g,t in zip(rhs,[y**j for j in range(6)]+[Z])])+[diag]
    return SimpleNamespace(f=q,al=al,fill=fill,e=e,Y=yys,G=gs,H=hs,rows=[*H0.rows,row])

f=tighter()
Y,G,H=f.Y,f.G,f.H
e=f.e
late=[f.fill[i] for i in (0,1,3)]
inds=[6,2,3,4,5,7]
ys=[Y[i] for i in inds]
sites=[e*t for t in ys]
ref=[*sites,*late]
L9=hull(ref);dL=L9.derivative()
Phi=hull([I,f.f.xb,f.f.st])
tests=[Phi.derivative(),Phi+2*X*Phi.derivative(),Phi]
rows=[[p(t)/nz(dL(t)) for t in ref] for p in tests]
hi=[[dot(f.rows[i],[t**6 for t in Y])-Y[i]**7/7-B(Q(15,7))*G[i],
      dot(f.rows[i],[t*t*h for t,h in zip(Y,H)]),
      dot(f.rows[i],[t**3*h for t,h in zip(Y,H)])] for i in inds]
rat=[[a/nz(H[i]) for a in r] for r,i in zip(hi,inds)]
readers=[x[6:] for x in rows]
target=[sol(readers,[-dot(x[:6],a) for x in rows]) for a in zip(*rat)]
Omega=X*Phi*L9
head=S["HEAD"]
for k,t in enumerate(late):
    y=t/nz(e);h=nz(t*e**3*f.al/nz(moment(quo(Omega,t))))
    YY,HH,GG=[*Y,y],[*H,h],[*G,Z]
    v=[y,y*y/2,y**3/3,y**4/4+head.la*h,
       y**5/5+head.P(y)*h,y**6/6+head.C(y)*h,h,head.Q(y)*h,head.R(y)*h]
    M=[[t**j for t in YY] for j in range(6)]+[GG,HH,[a*b for a,b in zip(YY,HH)]]
    row=sol(M,v);nz(row[-1])
    hs=[dot(row,[t**6 for t in YY])-y**7/7,
        dot(row,[t*t*h for t,h in zip(YY,HH)]),dot(row,[t**3*h for t,h in zip(YY,HH)])]
    res=[a-h*v[k] for a,v in zip(hs,target)]
    actual=tuple(S["sign"](a) for a in res)
    assert all(actual),res
    print("physical site",t.str(8,radius=False),":",
          *(a.str(6,radius=False) for a in res),"; all strict")
