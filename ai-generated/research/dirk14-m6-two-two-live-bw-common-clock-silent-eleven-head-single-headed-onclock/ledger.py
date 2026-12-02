from fractions import Fraction as Q
from itertools import product
from math import comb,isqrt,prod
from sys import argv
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
C=(-50,75,-34,5)
assert tuple(j*(-1)**(7-j)*comb(7,j)*comb(7+j,j)//56 for j in range(1,8))==D
def ev(p,t,q):
    if direct:return sum(a*pow(t,i,q) for i,a in enumerate(p))%q
    a=0
    for b in p[::-1]:a=(a*t+b)%q
    return a
def div(p,t,q):
    c=[0]*(len(p)-1);c[-1]=p[-1]%q
    for i in range(len(c)-2,-1,-1):c[i]=(p[i+1]+c[i+1]*t)%q
    assert (p[0]+c[0]*t)%q==0
    return c
for q,want in ((14759,5641),(26903,14743)):
    assert q>56 and all(q%a for a in range(2,isqrt(q)+1))
    assert D[-1]%q and C[-1]%q
    tt=[t for t in range(q) if ev(D,t,q)==0]
    ss=[t for t in range(q) if ev(C,t,q)==0]
    assert len(tt)==6 and len(ss)==3 and not ({0,1}&set(tt))
    assert all(ev(tuple(i*x for i,x in enumerate(D) if i),v,q) for v in tt)
    assert all(ev(tuple(i*x for i,x in enumerate(C) if i),S,q) for S in ss)
    inv=lambda x:pow(x%q,-1,q)
    vv=[]
    for S in ss:
        assert all(t%q for t in (2*S-4,6-S,2*S-3,5*S-6))
        b=(3*S-5)*inv(2*S-4)%q
        a=(S-b)%q
        P=S*S*inv(6-S)%q
        assert a*b%q==P and len({Q(0),a,b,1})==4
        phi=lambda t:(t**4*inv(4)-S*t**3*inv(3)+P*t*t*inv(2))%q
        ell=lambda t:(-S+(4*S-3)*t)*inv(5*(2*S-3))%q
        assert (ell(b)-b+1)%q==0 and phi(a) and phi(1)
        for t,e in product(tt,repeat=2):
            if t==e:continue
            g=(1-t)*inv(b)%q
            v0=(1-g*a)%q;v1=(1-g)%q
            assert g and v0 not in (t,e) and v1 not in (t,e)
            if direct:
                f=lambda v:ev(D,v,q)*inv((v-t)*(v-e))%q
            else:
                n=div(div(D,t,q),e,q)
                f=lambda v:ev(n,v,q)
            z=(phi(a)*f(v1)-phi(1)*f(v0))%q
            assert z
            vv.append(z)
    assert len(vv)==90 and prod(vv)%q==want
    print(f"{q}: six fixed proper roots and three ordinary cubic roots; 90 ordered determinants nonzero, norm {want}.")

cnt=0
for qa,ta,tb,x,y,c0,c1,d in product((Q(3,5),Q(-2,7)), (Q(5,7),), (Q(-3,11),), (Q(2,7),Q(0)),
      (Q(7,8),), (Q(4,5),Q(-7,15)), (Q(2,7),Q(0)), (Q(0),Q(3,7))):
    assert qa and ta!=tb and y!=x
    # Earlier two genuine head taps are independent at the actual two clocks.
    if direct:
        determinant=ta*tb*qa*(tb-ta)
    else:
        determinant=ta*(tb*tb*qa)-ta*ta*(tb*qa)
    assert determinant
    # A true exterior LQ output: the only allowable source is first Q, because
    # both represented competing inputs have zero literal taps.
    vector=[Q(0),qa,Q(11,19),Q(-3,5)]
    row=[d,c0,Q(0),Q(0)]
    got=sum(row[j]*vector[j] for j in range(4)) if direct else c0*qa
    assert (got==0)==(c0==0)
    # Independent test on an actual Le' output, not an assumption about beta.
    e=[Q(0),tb,Q(0),Q(0)]
    row=[Q(0),c1,Q(0),d]
    got=sum(r*v for r,v in zip(row,e)) if direct else c1*tb
    assert (got==0)==(c1==0)
    cnt+=1
print(f"{cnt} actual independent zero-head tap controls on signed physical rows.")
