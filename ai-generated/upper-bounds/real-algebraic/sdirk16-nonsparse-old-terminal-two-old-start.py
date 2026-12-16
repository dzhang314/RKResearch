#!/usr/bin/env python3
"""Two old initial live rows in the no-paid-kernel chart."""
from pathlib import Path
from runpy import run_path
from sys import argv
assert __debug__

def terminal_independent_regular():
    from sympy import QQ
    from sympy.polys.rings import ring
    A,a=ring("a",QQ)
    formal=run_path(str(Path(__file__).resolve().parent/
                        "sdirk16-affine-linked-terminal-one-third-replay.py"))
    _,X,_,D,S2,e,H,_,b,Q,K,C,J,_,_=formal["affine"](A,a,[A.zero]*7)

    def check(old,K,C,cs,J,Q,scale,forbidden,expected):
        assert Q*scale==cs*(J(K)-K)+C*K
        R=J(X*K)
        for i,y in enumerate(old):
            Ky,Ry,Cy=(p.evaluate(X,y)for p in (K,R,C))
            for j,z in enumerate(old):
                if i==j:continue
                Kz,Rz,Cz=(p.evaluate(X,z)for p in (K,R,C))
                # Cleared physical first-two comparison of S(XV).
                N=cs*Ky*Rz-cs*Ky*Kz*z+y*Cz*Ky*Kz-(Ry-y*Ky)*Kz*(cs+(z-y-2)*Cz)
                assert Cy.gcd(N)==expected[i]
                forbidden.exquo(expected[i])
    check((A.one,a,b),K,C,3*D*S2,J,Q,2*H,
          H*D*S2*e,((a-3)*S2,a-2,D))
    P,X=ring("X",A.to_domain());G=P.ground_new
    b=4-a;s=a*b/2-1
    K=-X*X/2+2*X-1
    C=G(5*s+2)-G(s+2)*X
    J=lambda f:P.from_dict({(j+1,):v/(j+1)for (j,),v in f.items()})
    Q=(X-1)*(X-G(a))*(X-G(b))
    check((A.one,a,b),K,C,3*s,J,Q,A.one,-2*s,(a*a-4*a+2,A.one,A.one))
    print("Two old initial live sites: 12 exact regular gcd cuts, independent of terminal.",flush=True)

terminal_independent_regular()
if argv[1:]==["--regular-only"]:raise SystemExit
assert argv[1:]==[]

ap=run_path(str(Path(__file__).resolve().parent/"sdirk16-nonsparse-affine-old-pair.py"))
p=ap["p"]
Ball,one,zero,cover,RT,peval,margin,K0,C0,sep=(p[k]for k in
    ("Ball","one","zero","cover","RT","peval","margin","K","C","sep"))
old_data=ap["old_data"]
out=[]
def check(old,K,co,yi):
    y=old[yi]
    for zi,z in enumerate(old):
        if zi==yi:continue
        T=old[3-zi-yi]
        R=RT(T)
        Fy=peval(R,y)/sep(peval(K,y))
        Fz=peval(R,z)/sep(peval(K,z))
        rr=Fz-(1+(z-y-2)*co(z))*Fy
        out.append(rr)
for aa,yi in ((2,1),(3,0)):
    a=Ball.fromval(aa)
    K,C=old_data(a)
    check([one,a,2*a-1],K,lambda x:peval(C,x),yi)
assert len(out)==4 and min(map(margin,out))>32*Ball.unit
# For g_b=0, rule out every old first row, regardless of the terminal.
hull=p["hull"]
J=p["prior"]["JN"]
aa=cover([Ball.fromval(j)for j in (-17,39,-24,4)],110)
assert len(aa)==3
for a in aa:
    old=[one,a,2*a-1]
    K,C=old_data(a)
    for x in old:sep(peval(C,x))
    assert margin(peval(J(hull(old)),old[2]))>Ball.unit//32
print("Four old-terminal zero-scale cuts, three zero-third ingress guards.")
