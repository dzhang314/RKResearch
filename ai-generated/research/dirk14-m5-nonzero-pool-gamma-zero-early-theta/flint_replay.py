"""Independent FLINT first-three read using exact finite matrix inverses."""
from flint import nmod_mat as M,nmod_poly as P
from itertools import permutations
D=[1,-27,225,-825,1485,-1287,429]
EXPECTED={1237:(82,196),1361:(67,205),202751:(101980,18913),202987:(187978,65220)}
for p,exp in EXPECTED.items():
    dp=P(D,p)
    roots=sorted(int(-q[0]/q[1]) for q,m in dp.factor()[1] if m==1 and q.degree()==1)
    assert len(roots)==6 and dp.gcd(dp.derivative()).degree()==0
    inv=lambda z:pow(int(z)%p,-1,p)
    def lerp(a,b,c,d,x):return (c*(b-x)+d*(x-a))*inv(b-a)%p
    s1=s2=1;n=0
    for a,b,c in permutations(roots,3):
        assert (2*b-a)%p and (2*a-b)%p
        wa=a**3*inv(6)%p;wb=b**3*(2*a-b)*inv(6*(2*b-a))%p
        h=3*a*inv(2)%p
        n21,n22=map(int,(M([[a,b],[a*a,b*b]],p).inv()*M([[b*b*inv(2)],[b**3*inv(3)+wb]],p)).entries())
        fa=(a**5*inv(2)-a**5*inv(5))*inv(wa)%p
        fb=(n21*a**4+n22*b**4-b**5*inv(5))*inv(wb)%p
        f4=lerp(a,b,fa,fb,c)
        fW=lerp(a,b,a*inv(2),(n21*wa+n22*wb)*inv(wb),c)
        data=M([[a**j,b**j,c**j] for j in range(1,4)],p).inv()*M(
            [[c*c*inv(2),0],[c**3*inv(3),1],[c**4*inv(4),h]],p)
        u,v=[[int(data[i,j]) for i in range(3)] for j in range(2)]
        piv=(sum(x*y**4 for x,y in zip(v,(a,b,c)))-f4)%p
        assert piv
        wc=(c**5*inv(5)-sum(x*y**4 for x,y in zip(u,(a,b,c))))*inv(piv)%p
        res=(sum((x+y*wc)*w for x,y,w in zip(u,v,(wa,wb,wc)))-fW*wc)%p
        assert res
        s1=s1*piv%p;s2=s2*res%p;n+=1
    assert n==120 and (s1,s2)==exp
    print(f"FLINT {p}: {n} ordered proper triples, products {(s1,s2)}.")
