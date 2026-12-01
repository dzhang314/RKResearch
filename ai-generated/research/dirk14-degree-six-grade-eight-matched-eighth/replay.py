"""All matched old-kernel eighth roots, with literal tap and high-read guards."""
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from pathlib import Path
from runpy import run_path

from sympy import Poly, sympify

root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    prv=run_path(str(root/"dirk14-degree-six-grade-eight-seventh-old-kernel/replay.py"))
old, head = prv["old"], prv["head"]
Q,O,I,ev,mul,add,scale,rem,sign,poly,sturm,variation,gcd_chain = (
    prv[k] for k in ("Q","O","I","ev","mul","add","scale","rem","sign","POL","sturm","variation","gcd_chain"))
sub = lambda p,q:add(p,scale(q,-1))
def hull(xs):
    p=[I]
    for x in xs:
        p=mul(p,[-x,I])
    return p

def div_monic(p,q):
    assert q[-1]==I
    p=list(p)
    ans=[]
    while len(p)>=len(q):
        h=p.pop()
        n=len(p)-len(q)+1
        for k in range(len(q)-1):
            p[n+k]-=h*q[k]
        ans.append(h)
    return ans[::-1],p

def quotient(p,q):
    a,r=div_monic(p,q)
    # Mathematical exact divisibility is supplied by the live clock evaluation identities.
    assert all(0 in x for x in r)
    return a

def detr3(a,b,c):
    k=[sub(mul(b[i],c[j]),mul(b[j],c[i])) for (i,j) in [(1,2),(2,0),(0,1)]]
    return add(*(scale(u,t) for u,t in zip(k,a)))

def roots(f):
    assert 0 not in f[-1]
    st=sturm(f)
    vneg=variation([sign(p[-1])*(-1)**(len(p)-1) for p in st])
    vpos=variation([sign(p[-1]) for p in st])
    what=lambda a:variation([sign(ev(p,Q(a))) for p in st])
    b=1
    while not (what(-b)==vneg and what(b)==vpos):
        b*=2
        assert b<=2**20
    def aux(lo,hi,vl,vh):
        if vl==vh:return []
        if vl==vh+1 and hi-lo<Fraction(1,10**22):
            return [Q(lo).union(Q(hi))]
        for m in ((lo+hi)/2,(2*lo+hi)/3,(lo+2*hi)/3,(3*lo+hi)/4,(lo+3*hi)/4):
            if any(0 in ev(f,Q(m)) for f in st):
                continue
            vm=what(m)
            return aux(lo,m,vl,vm)+aux(m,hi,vm,vh)
        raise AssertionError("No strict cubic Sturm split")
    rr=aux(Fraction(-b),Fraction(b),vneg,vpos)
    assert len(rr)==vneg-vpos
    return rr

qqs=[poly(a)+[O]*(4-len(poly(a))) for a in prv["qs"]]
als=list(map(prv["lift"],prv["als"]))
xs=prv["lc"]
Hs,Us=[[prv["lift"](v) for v in prv[k]] for k in ("hs","us")]
phi=hull(xs)
ap=list(map(poly,head["aa"]))
bp=list(map(prv["lift"],head["bb"]))
cp=list(map(poly,head["cc"]))
lp=list(map(poly,head["ell"]))
BB=old["B5"]
oldsites=old["sites"]

def tight_old_branches():
    # A tighter isolation using the very same exact Sturm chain.
    ve=prv["ve"]
    def isolate(lo,hi,vl,vh):
        if vl==vh:return []
        if vl==vh+1 and hi-lo<Fraction(1,10**48):
            eta=Q(lo).union(Q(hi))
            ee=ev(prv["EE"],eta)
            assert 0 not in ee
            return [(eta,-ev(prv["FF"],eta)/ee)]
        # Skip a split only if a Sturm value's outward enclosure is ambiguous.
        for m in ((lo+hi)/2,(2*lo+hi)/3,(lo+2*hi)/3,(3*lo+hi)/4,(lo+3*hi)/4):
            if any(0 in ev(f,Q(m)) for f in prv["st"]):
                continue
            vm=ve(m)
            return isolate(lo,m,vl,vm)+isolate(m,hi,vm,vh)
        raise AssertionError("No strict Sturm split")
    bs=isolate(Fraction(-1),Fraction(1),prv["vneg"],prv["vpos"])
    assert len(bs)==len(prv["candidates"])
    return bs

t= head["t"]
zero_poly=lambda p:[O] if p==0 else poly(sympify(p).subs(t,head["w"]))
card_data=[(poly(head["J"](p,head["w"])),zero_poly(head["K5"](p)),
            prv["lift"](Poly(p,t).nth(5)),zero_poly(p))
           for p in head["cards"]]
Ts,Rs=[[zero_poly(p) for p in head[k]] for k in ("T","R")]
d6=prv["lift"](head["F"].to_sympy(head["A"][5][5]))
mu=prv["lift"](head["F"].to_sympy(head["mu"]))
count=[]
kept=[]
for eta,x7 in tight_old_branches():
    assert 0 not in eta
    p,q=[[v*eta**j if j else O for j,v in enumerate(a)]for a in old["basis"]]
    p=p[:-1]
    qp,qq=[[sum((v*qqs[j-1][i] for j,v in enumerate(a) if j),O) for i in range(4)]
           for a in (p,q)]
    b1,b2=[sum((v*als[j-1] for j,v in enumerate(a) if j),O) for a in (p,q)]
    D=sub(scale(qp,b2),scale(qq,b1))
    H=sub(scale(q,b1),scale(p,b2))
    U=sub(mul(qq,p),mul(qp,q))
    assert 0 not in D[-1] and 0 not in H[-1]
    assert len(gcd_chain(H,D))==1
    pi=ev(prv["PiA"],x7)
    assert 0 not in pi
    h7=ev(prv["hpA"],x7)/pi
    u7=ev(prv["upA"],x7)/pi
    gap7=[x7**j*h7-ev(l,x7) for j,l in enumerate(lp)]
    assert 0 not in ev(phi,x7)
    r7=ev(D,x7)/ev(phi,x7)
    gh=[sub([O]*j+H,mul(l,D)) for j,l in enumerate(lp)]
    ge=[add(mul(a,H),scale(U,b),mul(c,D)) for a,b,c in zip(ap,bp,cp)]
    pp=[quotient(sub(quotient(g,phi),[r7*a]),[-x7,I]) for g,a in zip(gh,gap7)]
    ee=[quotient(quotient(g,phi),[-x7,I]) for g in ge]
    det=detr3(gap7,pp,ee)
    assert len(det)==4 and 0 not in det[-1]
    rr=roots(det)
    count.append(len(rr))
    for x8 in rr:
        assert all(0 not in x8-x for x in xs+[x7])
        assert all(0 not in eta*x8-x for x in oldsites)
        den=ev(D,x8)
        assert 0 not in den
        h8,u8=ev(H,x8)/den,ev(U,x8)/den
        assert 0 not in h8 and 0 not in u8
        delta8=[ev(g,x8)/den for g in gh]
        E=[ev(g,x8)/den for g in ge]
        pairs=[(i,j,gap7[i]*delta8[j]-gap7[j]*delta8[i]) for i,j in [(0,1),(0,2),(1,2)]]
        i,j,piv=next(t for t in pairs if 0 not in t[2])
        tap=(-E[i]*delta8[j]+E[j]*delta8[i])/piv
        self_=(gap7[j]*E[i]-gap7[i]*E[j])/piv
        assert all(0 in (e+g*tap+d*self_) for e,g,d in zip(E,gap7,delta8))
        assert 0 not in tap and 0 not in self_
        row7=[ev(j,x7)+h7*ev(k,x7)+u7*b for j,k,b,_ in card_data]+[O]
        row8=[ev(j,x8)+h8*ev(k,x8)+u8*b-tap*ev(l,x7)-self_*ev(l,x8)
              for j,k,b,l in card_data]+[tap,self_]
        newX,newH,newU=xs+[x7,x8],Hs+[h7,h8],Us+[u7,u8]
        # Independently re-evaluate the literal 9 reads at each new ordinal.
        for n,row in ((6,row7),(7,row8)):
            x,h,u=newX[n],newH[n],newU[n]
            def read(v):
                return sum((a*b for a,b in zip(row,v)),O)
            for j,t in enumerate(Ts):
                assert 0 in (read([y**j for y in newX])-x**(j+1)/(j+1)
                             -h*ev(t,x)-(u if j==5 else O))
            for j,r in enumerate(Rs):
                assert 0 in (read([y**j*h for y,h in zip(newX,newH)])
                             -h*ev(r,x)-(mu*u if j==2 else O))
        au7=sum((a*u for a,u in zip(row7,newU)),O)
        au8=sum((a*u for a,u in zip(row8,newU)),O)
        assert 0 not in au8
        assert 0 not in au8-d6*u8
        kept.append(dict(eta=eta,D=D,X=newX,H=newH,U=newU,tap=tap,diag=self_,
                         row7=row7,row8=row8,au=(d6*Us[5],au7,au8)))
assert count==[3,1,1,3,3,3,3] and len(kept)==17
print("Exhaustive exact matched eighth cubic root counts: 3,1,1,3,3,3,3 (17 total).")
print("All 17: disjoint literal labels, no Cramer/mark pivot loss, both new heights and actual seventh tap/self live.")
print("All 17 true eighth outputs Ahat U are nonzero and yield a distinct profile from h P3+R U on the actual eight rows.")
