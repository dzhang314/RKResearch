from itertools import combinations, permutations
from math import comb, isqrt
import runpy
import sys


def residues(mode, quotient):
    QF = runpy.run_path(quotient)["E"]
    data = (
        (2819,(492,824,1107,1410,1713,1996,2328)),
        (3877,(55,530,989,1939,2889,3348,3823)),
    )
    L = [(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    for p,expected in data:
        QF.p=p
        assert all(p%j for j in range(2,isqrt(p)+1))
        assert L[-1]%p and all(p%j for j in (2,3,4,5))
        ev=lambda f,x:sum(q*pow(x,i,p) for i,q in enumerate(f))%p
        roots=tuple(z for z in range(p) if ev(L,z)==0)
        assert roots==expected and 0 not in roots
        assert all(ev([i*L[i] for i in range(1,8)],z) for z in roots)
        def check(a,b,c,d,g,h):
            sites=(a,b,c,d)
            assert all(z.unit(mode) for z in sites)
            assert all((z-w).unit(mode) for z,w in combinations(sites,2))
            G=2*a*b*(a+b)+c*(a*a+b*b-6*a*b)
            assert G.x==G.y==0
            def J(coeff,z,k):
                return sum(q*z**(i+k+1)*pow(i+k+1,-1,p) for i,q in enumerate(coeff))
            V2 = (a*b,-a-b,QF(1))
            V3 = (-a*b*c,a*b+c*(a+b),-a-b-c,QF(1))
            E = lambda z:J(V2,z,0)
            if mode=="standard":
                P=lambda z:J(V2,z,1)-c*J(V2,z,0)
                R=lambda z:J(V2,z,2)-c*J(V2,z,1)
                F=lambda z:sum(q*z**(i+2)*pow((i+1)*(i+2),-1,p) for i,q in enumerate(V2))
            else:
                P=lambda z:J(V3,z,0)
                R=lambda z:J(V3,z,1)
                integrated=(QF(),*(q*pow(i+1,-1,p) for i,q in enumerate(V2)))
                F=lambda z:J(integrated,z,0)
            assert all(E(z).unit(mode) and P(z).unit(mode) for z in (a,b,c))
            if mode=="standard":
                Pg,Ph,Pd=(P(z) for z in (g,h,d))
                D=(h-g)*Pg*Ph*R(d)-(h-d)*Ph*Pd*R(g)-(d-g)*Pg*Pd*R(h)
            else:
                M=[[P(z),z*P(z),R(z)] for z in (g,h,d)]
                D=sum((-1)**sum(t[i]>t[j] for i,j in combinations(range(3),2))*
                      M[0][t[0]]*M[1][t[1]]*M[2][t[2]]
                      for t in permutations(range(3)))
            assert D.unit(mode)
            D=F(d)*(d-a)*(d-b)*(d-c)-P(d)*E(d)
            assert D.unit(mode)
        counts=[0,0]
        QF.B=QF.C=0
        for a,b in combinations(roots,2):
            lead=6*a*b-a*a-b*b
            assert lead%p
            c=2*a*b*(a+b)*pow(lead,-1,p)%p
            for d in roots:
                if d in (a,b):
                    continue
                check(QF(a),QF(b),QF(c),QF(d),QF(a),QF(b))
                counts[0]+=1
        for b,c,d in permutations(roots,3):
            lead=2*b+c
            assert lead%p
            inv=pow(lead,-1,p)
            QF.B,QF.C=(2*b*b-6*b*c)*inv%p,b*b*c*inv%p
            check(QF(0,1),QF(b),QF(c),QF(d),QF(b),QF(c))
            counts[1]+=1
        assert counts == [105,210]


if __name__=="__main__":
    mode,quotient=sys.argv[1:]
    assert mode in ("standard","direct")
    residues(mode,quotient)
    print("nonzero complement: all inner primitive guards at 2819 and 3877")
    print("strict fourth-prefix determinant and fourth head guard: 105 linear and 210 entire quadratic roles at both places")
