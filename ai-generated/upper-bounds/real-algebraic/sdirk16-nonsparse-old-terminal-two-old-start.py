#!/usr/bin/env python3
"""Two old initial live rows in the no-paid-kernel chart."""
from pathlib import Path
from runpy import run_path
from sys import argv
assert __debug__

def terminal_independent_two_old():
    from sympy import QQ
    from sympy.polys.rings import ring
    A,a=ring("a",QQ)
    formal=run_path(str(Path(__file__).resolve().parent/
                        "sdirk16-affine-linked-terminal-one-third-replay.py"))
    _,X,_,D,S2,e,H,_,b,Q,K,C,J,_,_=formal["affine"](A,a,[A.zero]*7)

    def check(old,K,C,ks,cs,J,Q,scale,forbidden,expected):
        assert Q*scale==cs*(J(K)-K)+C*K
        R=J(X*K+Q*ks)
        for i,y in enumerate(old):
            Ky,Ry,Cy=(p.evaluate(X,y)for p in (K,R,C))
            for j,z in enumerate(old):
                if i==j:continue
                Kz,Rz,Cz=(p.evaluate(X,z)for p in (K,R,C))
                # Cleared physical first-two comparison of S(XV+EQ).
                N=cs*Ky*Rz-cs*Ky*Kz*z+y*Cz*Ky*Kz-(Ry-y*Ky)*Kz*(cs+(z-y-2)*Cz)
                assert Cy.gcd(N)==expected[i]
                forbidden.exquo(expected[i])
    check((A.one,a,b),K,C,2*D,3*D*S2,J,Q,2*H,
          D*S2,(S2,A.one,D))
    P,X=ring("X",A.to_domain());G=P.ground_new
    b=4-a;s=a*b/2-1
    K=-X*X/2+2*X-1
    C=G(5*s+2)-G(s+2)*X
    J=lambda f:P.from_dict({(j+1,):v/(j+1)for (j,),v in f.items()})
    Q=(X-1)*(X-G(a))*(X-G(b))
    check((A.one,a,b),K,C,A.one,3*s,J,Q,A.one,-2*s,(a*a-4*a+2,A.one,A.one))
    print("Two old initial live sites: 12 exact gcd cuts, including zero scale, independent of terminal.",flush=True)

terminal_independent_two_old()
if argv[1:] in (["--symbolic-only"],["--regular-only"]):raise SystemExit
assert argv[1:]==[]

ap=run_path(str(Path(__file__).resolve().parent/"sdirk16-nonsparse-affine-old-pair.py"))
p=ap["p"]
Ball,one,cover,peval,margin,sep=(p[k]for k in ("Ball","one","cover","peval","margin","sep"))
old_data=ap["old_data"]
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
print("Three zero-third old-first ingress guards.")
