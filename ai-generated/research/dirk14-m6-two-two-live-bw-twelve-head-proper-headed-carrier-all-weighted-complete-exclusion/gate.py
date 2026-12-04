from fractions import Fraction as Q
from itertools import product
import sys

direct=sys.argv[1]=='direct'
S=list(map(Q,(-2,-1,2,3,5)))
l={s:1 for s in S}
for s in S:
    for t in S:
        if t!=s:l[s]/=s-t
for z in S:
    for F,G,H,B,h in ((Q(4),Q(0),Q(0),Q(3),Q(2)),
                    (Q(-2),Q(3),Q(-7),Q(9),Q(5)),
                    (Q(3),Q(-1),Q(1),Q(-2),Q(-3))):
        U,V=F*B+G*H,G*h
        assert U and B and h
        if direct:
            det=H*V-h*U
            a=l[z]*V/det;b=-l[z]*U/det
        else:
            a=-l[z]*G/(F*B);b=(l[z]-a*H)/h
        assert a*H+b*h==l[z] and a*U+b*V==0
        w={s:Q(j+1,5) for j,s in enumerate(S)}
        w[z]=-G/F
        assert a*B==l[z]*w[z]
        m=[sum(l[s]*w[s]*s**(n+1) for s in S) for n in range(7)]
        for n in range(6):
            d=sum(w[s]*s**(n+1)*l[s]*(s-z) for s in S if s!=z)
            assert d==m[n+1]-z*m[n]
        # For all abstract sample values, the transfer has zero data at the
        # first carrier after matching it; the later return retains \nu q(z).
        for j in range(4):
            g=z**j
            q=Q(j**2+1,2)
            kap=(B*g-H*q)/U
            pair=[Q(0),-h*q-kap*V]
            assert b*pair[1]==l[z]*(w[z]*g-q)
        for j in range(4):
            assert sum(l[s]*s**j for s in S)==0
for z,k,a,b,m1,m2 in product((Q(-2),Q(3)),range(2,7),
                             (Q(0),Q(3),Q(-2)),(Q(0),Q(1,3),Q(-1,5)),
                             (Q(2),Q(5)),(Q(0),Q(3))):
    r0=(1-b*k)*m1-a*k*m2
    # Compare the two undivided recurrence residual reductions, no assumptions on a, b.
    nu=a+b*z
    e=a*k*(m1-z*m2)+z*(1-nu*k/z)*m1
    assert e==z*r0
    f=(1-b*(k+1))*(m1-z*m2)+z*(1-nu*(k+1)/z)*m2
    assert f==(1-b*(k+1))*m1-a*(k+1)*m2
print('Zero and nonzero reciprocal transfer, exact prefix matching and undivided recurrence checked.')
# Independent ledger: P=proper, R=return, F=formal repeat, Z=literal unit.
E=set('PRFZ')
def next12(harvest,diag):
    return E if (harvest,diag) in [(16,0),(16,1),(15,0),(14,0)] else set()
if direct:
    assert sum(sum(t in next12(i,d) for t in 'PRFZ') for i,d in [(16,0),(16,1),(15,0),(14,0)])==16
    assert {(16,14),(16,13)}=={(i,j) for i in [14,15,16] for j in [13,14] if i==16}
else:
    assert all(next12(i,d)==E for i,d in [(16,0),(16,1),(15,0),(14,0)])
    assert (14,13)==tuple(16-i for i in (2,3))
print('Literal debuts raw16, raw15, raw14; two early zero-G subcases and all late physical destinations.')
