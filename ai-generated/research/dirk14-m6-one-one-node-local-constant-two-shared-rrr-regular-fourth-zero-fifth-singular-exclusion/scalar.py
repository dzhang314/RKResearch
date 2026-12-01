#!/usr/bin/env python3
"""Complete singular actual fourth check without dividing by Q(m)."""
from ast import literal_eval
from pathlib import Path
from itertools import combinations
from collections import Counter
from flint import nmod_poly,fmpz_mod_poly_ctx,fq_default_poly_ctx
from sys import argv
from math import isqrt
from ratio_factors import FACTORS
Q0,U0=literal_eval(Path(__file__).with_name('primitive_coefficients.txt').read_text())
D0=(1,-27,225,-825,1485,-1287,429)
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
for p in (202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    P=lambda a=():nmod_poly(list(a),p)
    r,O,Z=P((0,1)),P((1,)),P()
    D=P(D0)
    fixed=tuple(sorted(int(a) for a,k in D.roots()))
    assert len(fixed)==6 and 0 not in fixed and 1 not in fixed
    assert {(1-t)%p for t in fixed}==set(fixed)
    d=429*O
    for x in fixed:d*=r-x
    assert d==D
    Q=[P(a) for a in Q0];U=[P(a) for a in U0]
    md=fmpz_mod_poly_ctx(p)
    guard=r*(r-1)*(r+1)*(r-2)*(2*r-1)*(r*r-4*r+1)*(5*r*r-14*r+5)
    S=[P(a) for a in FACTORS]
    assert [a.degree() for a in S]==[3,3,4,12]
    assert all(a.gcd(guard*Q[-1]*U[-1]).degree()==0 for a in S)
    assert all(a.gcd(b).degree()==0 for a,b in combinations(S,2))
    count=Counter()
    def syl(A,B,m,n,zero):
        assert A.degree()==m and B.degree()==n
        ca=[[A[i-j] if 0<=i-j<=m else zero for i in range(m+n)] for j in range(n)]
        cb=[[B[i-j] if 0<=i-j<=n else zero for i in range(m+n)] for j in range(m)]
        M=[list(x) for x in zip(*(ca+cb))]
        for i in range(len(M)):
            j=next((j for j in range(i,len(M)) if M[j][i]!=zero),None)
            if j is None:return False
            M[i],M[j]=M[j],M[i]
            c=M[i][i]
            for j in range(i+1,len(M)):
                t=M[j][i]/c
                for k in range(i+1,len(M)):M[j][k]-=t*M[i][k]
        return True
    for ix,F in enumerate(S):
        lead,parts=F.factor()
        assert int(lead)==int(F[F.degree()])
        rec=P([int(lead)])
        for g,k in parts:
            assert int(g[g.degree()])==1 and k>=1
            rec*=g**k
            M=md([int(a) for a in g]);assert M.is_irreducible()
            K=fq_default_poly_ctx(modulus=M)
            assert [int(c) for c in K.base_field().modulus()]==[int(c) for c in g]
            x,o,z=K([0,1]),K([1])[0],K([])[0]
            a=K.base_field().gen()
            def rd(f):return K([int(c) for c in f])(a)
            assert rd(F)==z and rd(guard)!=z
            h=a*a-4*a+1;m=5*a*a-14*a+5;dd=a*(a+1);t0=-dd/h
            vr=(o,a,t0)
            q=K([rd(f) for f in Q]);u=K([rd(f) for f in U])
            assert q.degree()==u.degree()==3
            if ix<3:
                l=x-vr[ix]
                qa,re=divmod(q,l);assert re.is_zero()
                ua,re=divmod(u,l);assert re.is_zero()
                assert qa.degree()==ua.degree()==2
                assert qa.gcd(ua).degree()==0
                if direct:assert syl(qa,ua,2,2,z)
                count[('old',ix)]+=g.degree()*k
                continue
            gg=q.gcd(u)
            assert gg.degree()==1 and gg[1]!=z
            x4=-gg[0]/gg[1]
            assert x4 not in (z,*vr) and q(x4)==u(x4)==z
            I=lambda f:K([0]+[w/(o*(i+1)) for i,w in enumerate(f)])
            p3=x*(x-1)*(x-a);ph=I(p3)
            el=K([a*(a+1),-6*(a-1)**2])/(5*(2-a)*(2*a-1))
            p4=(x-t0)*p3
            j=I(p4)
            e0=(p4*I(ph)-ph*j)(x4)
            e1=(-p4*(x-el)+j+ph*(el-t0))(x4)
            e2=t0-el(x4)
            for s,t in combinations(fixed,2):
                W=O
                for f in fixed:
                    if f not in (s,t):W*=r-f
                la=tuple(int(c)*o for c in W)
                k0=(a-2)*(a-1)**2*(2*a-1)*(a*a+8*a+1)
                T=a*a-a+1
                psi=K([k0*la[0]*(a+1)**2,3*(a-1)**2*T*la[1]*(a+1)**2,2*T*la[2]*(a+1)**2,3*la[3]*(a+1)**2,12*o])
                wa=K([c*dd**(4-j) for j,c in enumerate(la)])
                wb=K([c*(a+1)**(4-j) for j,c in enumerate(la)])
                wm=K([c*dd**(4-j)*x4**j for j,c in enumerate(la)])
                Un=-(2*a-1)*(2-a)*wm/12
                Vn=((2-a)*wa*(x4-a)-a*(2*a-1)*wb*(x4-1))/(a-1)
                E=e0*Vn**2+e1*Vn*Un+e2*Un**2
                assert psi.degree()==4 and E.degree()==8 and psi.gcd(E).degree()==0
                if direct:assert syl(psi,E,4,8,z)
                count['fourth']+=g.degree()*k
        assert rec==F
    assert count=={('old',0):3,('old',1):3,('old',2):4,'fourth':180}
    print(p,"10 old-clock (2,2) guards, 180 complete genuine (4,8) scale/fourth pairs all reject")
