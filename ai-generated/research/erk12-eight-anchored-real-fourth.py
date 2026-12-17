"""Private exact packet for the real-fourth seven-head eight-census chart.

Usage: python -B FILE ai-generated/research/erk12-seventh-phase-six-label-lobatto.py
"""
import ast
from hashlib import sha256
from pathlib import Path
import sys

text=Path(sys.argv[1]).read_text()
functions={f.name:ast.get_source_segment(text,f) for f in ast.parse(text).body if isinstance(f,ast.FunctionDef)}

def pinned(name,mark,length,digest):
    s=functions[name].split(mark,1)[0] if mark else functions[name]
    assert len(s.encode())==length and sha256(s.encode()).hexdigest()==digest
    return s

zero=pinned("proper_nonlocal_lobatto_both_raw_early","    T,av=ring('a',GF(p))",1399,
            "2b1b67f7572cb7181b86cb21878bfdf456e5af6bd99214d0d21b8b97f47e557a")
exec(compile(zero+"\nproper_nonlocal_lobatto_both_raw_early()\n","<pinned ordinary raw-zero guard>","exec"))

ordinary=pinned("proper_nonlocal_eight_anchored_eight_heads",None,2613,
                "beb744fb3b959fc86e279627f0791b97bf5588a2770f80704acad5e84f99420d")
mark="""

    # If one of the distinct old raws is headless at half, its
    # actual sixth zero fixes kappa, and excludes a later raw zero.
    half_zero=[]
    for z in roots:
        F=poly(z*X*D(z*X))
        r=F.rem(Q); b,fb=int(r.nth(1)),int(r.eval(h))
        assert F.eval(h)
        k=h**3*(h-1)**3*inv(6)*inv(F.eval(h))%p
        half_zero.append((25*k*b+h*(-2*inv(3)-500*k*fb))%p)
    assert half_zero==[63,57,97,64,64]
    print("real fourth half-ghost T*(0)",half_zero)

proper_nonlocal_eight_anchored_eight_heads()
"""
exec(compile(ordinary+mark,"<pinned real-fourth early and five-pool checks + marked cut>","exec"))

equal=pinned("proper_nonlocal_lobatto_equal_live10","        def tail(Q):",2418,
             "d2817ba708582d215dddb7e3aed0800574bc93b4f80a03b569065a384d34ca31")
consumer="""
        from itertools import permutations
        from math import prod
        roots=[r for r in range(p) if D(r)%p==0]
        ls=[r*inv(z)%p for r in roots if r!=z]
        reverse=W2*(x*f_s-R1)+U2*S1
        assert reverse.degree()==3
        beta={}
        for y in roots:
            cardinal=T.one
            for old in [0,1]+[value for value in roots if value!=y]:
                cardinal*=x-old
            beta[y]=T(y)*ev(J(cardinal),T.one)*T(ev(cardinal,T(y)).LC.inverse())
        unit=T(inv(z))
        values=[[ev(g1,T(y)) for y in ls],[ev(reverse,T(y)) for y in ls],
                [ev(H6,unit),ev(reverse,unit)],[]]
        s=(1-z)%p
        for a,u,t,q in permutations([value for value in roots if value!=s]):
            Ju=ev(g1,T((1-u)*inv(z)%p))
            Jt=ev(g1,T((1-t)*inv(z)%p))
            values[3].append(
                beta[u]*(a-2*u)*Ju*(u-a)*(u-t)*(u-q)*u
                +beta[t]*(2*t-a)*Jt*(t-a)*(t-u)*(t-q)*t
            )
        assert all(all(v) for v in values)
        return tuple(prod(norm(q.LC) for q in v)%p for v in values)

    p=113
    roots=[z for z in range(p) if D(z)%p==0]
    assert roots==[7,21,57,93,107] and 132%p
    half=[]
    res=[]
    for z in roots:
        P,F,E=db(p,z)
        assert P(D(X)).diff().eval(z) and E.degree()==3
        r=F.rem(P(5*X*X-5*X+1))
        half.append(int(r.nth(1))%p)
        for fac,m in S.factor_list(E)[1]:
            assert m==1 and fac.is_irreducible
            K=FiniteExtension(fac.monic())
            assert K.is_Field
            res.append((z,fac.degree(),check(p,z,K,K.generator)))
    assert half==[75,60,64,104,17]
    res.sort()
    assert res==[
        (7,3,(4,19,103,109)), (21,3,(28,15,12,50)), (57,3,(92,19,102,63)),
        (93,3,(10,74,112,95)), (107,1,(10,14,42,105)), (107,2,(6,31,7,95)),
    ]
    print("equal raw9/10: half",half,"proper Jp/reverse, unit H/reverse, unit tail",res)

proper_nonlocal_lobatto_equal_live10()
"""
exec(compile(equal+consumer,"<pinned equal-live10 front + proper and unit comparisons>","exec"))
