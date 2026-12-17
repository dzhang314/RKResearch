"""Seven genuine lives, the sole relative raw repeat at 5/6."""
import ast
from hashlib import sha256
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
provider = next(
    n for n in ast.parse(source).body
    if isinstance(n, ast.FunctionDef) and n.name == "proper_nonlocal_lobatto_equal_live10"
)
front = ast.get_source_segment(source, provider).split("        def tail(Q):", 1)[0]
assert len(front.encode()) == 2418
assert sha256(front.encode()).hexdigest() == "d2817ba708582d215dddb7e3aed0800574bc93b4f80a03b569065a384d34ca31"

consumer = """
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
        values=[[ev(g1,T(y)) for y in ls],[ev(reverse,T(y)) for y in ls],[]]
        s=(1-z)%p
        for a,u,t,q in permutations([value for value in roots if value!=s]):
            Ju=ev(g1,T((1-u)*inv(z)%p))
            Jt=ev(g1,T((1-t)*inv(z)%p))
            n=a*u*t
            den=u*t+(a-u)*(a-t)
            values[2].append(
                beta[u]*(a-2*u)*Ju*(u-a)*(u-t)*(u-q)*(den*u-n)
                +beta[t]*(2*t-a)*Jt*(t-a)*(t-u)*(t-q)*(den*t-n)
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
        (7,3,(4,19,104)), (21,3,(28,15,62)), (57,3,(92,19,51)),
        (93,3,(10,74,14)), (107,1,(10,14,50)), (107,2,(6,31,99)),
    ]
    print("seven lives, relative raw repeat: half",half,
          "proper Jp/reverse/raw-checkpoint",res)

proper_nonlocal_lobatto_equal_live10()
"""
exec(compile(front+consumer, "<pinned equal-live10 front + seven-live comparison>", "exec"))
