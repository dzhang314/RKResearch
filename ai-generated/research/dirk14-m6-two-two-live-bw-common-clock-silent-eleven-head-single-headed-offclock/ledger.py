from fractions import Fraction as Q
from sys import argv
direct=argv[1]=="direct"
one=(Q(1),); A=(Q(0),Q(1))
def plus(a,b):
    k=max(len(a),len(b))
    z=[(a[j] if j<len(a) else 0)+(b[j] if j<len(b) else 0) for j in range(k)]
    while len(z)>1 and not z[-1]:z.pop()
    return tuple(z)
def sc(a,b):return tuple(t*b for t in a)
def times(*v):
    a=one
    for q in v:
        z=[Q(0)]*(len(a)+len(q)-1)
        for i,t in enumerate(a):
            for j,w in enumerate(q):z[i+j]+=t*w
        while len(z)>1 and not z[-1]:z.pop()
        a=tuple(z)
    return a
def pw(a,n):return times(*[a]*n)
def ev(a,t):return sum((x*t**i for i,x in enumerate(a)),Q(0))
quartic=tuple(map(Q,(21,-14,-276,60,1030)))
q2=(Q(203,250),Q(-28,5),Q(5936,515))
assert plus(sc(pw((-Q(7,50),Q(3,103),Q(1)),2),1030),q2)==quartic
assert q2[2]>0 and q2[1]**2-4*q2[2]*q2[0]==-Q(391216,64375)
U=times((-Q(1),Q(2)),(Q(1),Q(4)))
Xn=times(A,(-Q(2),Q(7))); dn=sc(times(A,(Q(1),Q(1))),-1)
Yn=times(A,(-Q(4),Q(5)))
assert plus(Xn,sc(dn,2))==Yn
ph=tuple(map(Q,(0,0,Q(3,20),Q(-2,5),Q(1,4))))
p=tuple(map(Q,(0,Q(-3,10),Q(3,2),Q(-11,5),1)))
assert p==times(A,(-Q(1),Q(1)),(Q(3,10),Q(-6,5),Q(1)))
assert ph==tuple([Q(0)]+[z/(i+1) for i,z in enumerate(times(A,(Q(3,10),Q(-6,5),Q(1))))])
f=[plus((v,),sc(A,w)) for v,w in zip(ph,p)]
expected=sc(times(pw(A,5),pw((-Q(4),Q(5)),3), (Q(1),Q(4)),quartic),-Q(1,1200))
assert len(expected)-1<=13
if direct:
    for a in [Q(i,4) for i in range(-6,8)]:
        n=ev(Yn,a);d=ev(U,a)
        lhs=sum((ev(z,a)*n**(i+2)*d**(4-i)/((i+1)*(i+2)) for i,z in enumerate(f)),Q(0))
        assert lhs==ev(expected,a)
else:
    total=(Q(0),)
    for i,z in enumerate(f):
        total=plus(total,sc(times(z,pw(Yn,i+2),pw(U,4-i)),Q(1,(i+1)*(i+2))))
    assert total==expected
print("Exact headless-third fibre (Sigma=6/5): ordinary J² coefficient identity, maximum degree 13.")
print("Positive completion: leading 5936/515, discriminant −391216/64375.")
print("Literal inverse-zero x excluded by c+ell(0)=7/5; no old 5Sigma−6 guard used.")
