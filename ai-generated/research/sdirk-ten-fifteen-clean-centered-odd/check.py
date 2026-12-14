"""Replay the same odd-coefficient proof for every clean Gauss choice."""
from kernel import check_chart

if not __debug__:
    raise RuntimeError("Run without Python optimization")


def check(p):
    inv=lambda x:pow(x,-1,p)

    def polynomial(nodes):
        f=[1]
        for a in nodes:
            f=[(x-a*y)%p for x,y in zip([0]+f,f+[0])]
        return f

    def value(f,x):
        return sum(c*pow(x,k,p) for k,c in enumerate(f))%p

    legendre=[-inv(252),5*inv(42),-5*inv(6),20*inv(9),-5*inv(2),1]
    nodes=[a for a in range(p) if value(legendre,a)==0]
    assert len(nodes)==5
    for a in nodes:
        other=[v for v in nodes if v!=a]
        r0=polynomial(other)
        gamma=(sum(c*inv(k+1) for k,c in enumerate(r0))*inv(2*value(r0,a)))%p
        trace=polynomial([2*(v-a) for v in other])
        args=(2*(gamma-a),2*gamma,trace)
        ds,da=check_chart(p,True,*args),check_chart(p,False,*args)
        print("prime %4d, a=%4d: star/arithmetic degrees %d/%d, all quotient checks passed."
              % (p,a,ds,da))


for p in (1997,2203):
    check(p)
print("PASS: the clean-centered odd coefficient is excluded at every Gauss node.")
